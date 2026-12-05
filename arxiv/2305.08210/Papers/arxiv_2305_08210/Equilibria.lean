module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_08210.Defs

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Equilibria, Basic Reproduction Number, and Jacobian Analysis (`arXiv:2305.08210`)

Equilibrium classification, true and printed basic reproduction numbers, exact Fréchet derivative
and `3 × 3` Jacobian matrix, and erratum disproofs for the autonomous HBV model of Abdallah
Alsammani, *Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus Transmission
Models* (`arXiv:2305.08210v1`, `Main.tex`). All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08210.HBV.dfe`, `dfe_mem_nonnegOrthant`, `autoField_dfe`: disease-free
  equilibrium `(Λ / μ₁, 0, 0)`.
- `Papers.arxiv_2305_08210.HBV.basicReprodNum`, `basicReprodNum_pos`,
  `effBeta_mul_dfe_mul_effProd`, `paperReprodNumOne`, `paperReprodNumTwo`: true basic reproduction
  number and the two discrepant expressions printed in the paper.
- `Papers.arxiv_2305_08210.HBV.endemicEq`, `autoField_endemicEq`, `endemicEq_pos_iff`,
  `endemicEq_mem_nonnegOrthant_iff`, `endemicEq_eq_dfe_iff`, `autoField_eq_zero_iff`,
  `eq_dfe_of_autoField_eq_zero_of_reprod_le_one`: true endemic equilibrium, orthant threshold, and
  complete equilibrium classification in `ℝ³`.
- `Papers.arxiv_2305_08210.HBV.paperEndemicEq`,
  `counterexample_paperEndemicEq_not_equilibrium`: counterexample disproving the paper's printed
  endemic equilibrium formula.
- `Papers.arxiv_2305_08210.HBV.jacobianMatrix`, `hasFDerivAt_autoField`,
  `isHurwitzStable_jacobianCLM_iff`, `paperDFEJacobian`,
  `paperDFEJacobian_ne_jacobianMatrix_dfe`, `paperDFEJacobian_always_isHurwitzStable`: exact
  Jacobian, Fréchet derivative, Hurwitz equivalence, and disproof of the printed DFE Jacobian.

## Source correspondence

- `\label{sys-2}`, Section 3.1: `HBV.dfe`, `HBV.endemicEq`, `HBV.autoField_eq_zero_iff`,
  `HBV.eq_dfe_of_autoField_eq_zero_of_reprod_le_one`, `HBV.paperEndemicEq`.
- Section 3.2, Section 3.2.1, Section 3.3, Section 3.4:
  `HBV.basicReprodNum`, `HBV.paperReprodNumOne`, `HBV.paperReprodNumTwo`,
  `HBV.jacobianMatrix`, `HBV.hasFDerivAt_autoField`, `HBV.paperDFEJacobian`.

## Formalization Notes

- Sections 3.1 and 3.4 misprint the endemic equilibrium (`HBV.paperEndemicEq`),
  which does not vanish under `HBV.autoField` (`counterexample_paperEndemicEq_not_equilibrium`).
- Section 3.2.1 prints a DFE Jacobian (`HBV.paperDFEJacobian`) omitting the `(0, 2)` and `(1, 2)`
  entries, making it unconditionally Hurwitz stable (`paperDFEJacobian_always_isHurwitzStable`).
- Sections 3.2.1 and 3.3 print two distinct incorrect reproduction-number formulas
  (`HBV.paperReprodNumOne` and `HBV.paperReprodNumTwo`).
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

namespace HBV

/-! ## 1. Disease-Free Equilibrium and Basic Reproduction Numbers -/

/-- The **disease-free equilibrium (DFE)** `(Λ / μ₁, 0, 0)` of the autonomous HBV system. -/
noncomputable def dfe (P : AutoParams) : State := mkState (P.Λ / P.μ₁) 0 0

/-- Defining equality for `HBV.dfe`. -/
theorem dfe_def (P : AutoParams) : dfe P = mkState (P.Λ / P.μ₁) 0 0 := by rfl

/-- First coordinate of `HBV.dfe P`. -/
@[simp, grind =] theorem dfe_zero (P : AutoParams) : dfe P 0 = P.Λ / P.μ₁ := by
  rw [dfe_def, mkState_zero]

/-- Second coordinate of `HBV.dfe P`. -/
@[simp, grind =] theorem dfe_one (P : AutoParams) : dfe P 1 = 0 := by
  rw [dfe_def, mkState_one]

/-- Third coordinate of `HBV.dfe P`. -/
@[simp, grind =] theorem dfe_two (P : AutoParams) : dfe P 2 = 0 := by
  rw [dfe_def, mkState_two]

/-- The disease-free equilibrium `HBV.dfe P` lies in `ODE.nonnegOrthant (Fin 3)`. -/
theorem dfe_mem_nonnegOrthant (P : AutoParams) : dfe P ∈ ODE.nonnegOrthant (Fin 3) := by
  rw [mem_nonnegOrthant_iff_coords, dfe_zero, dfe_one, dfe_two]
  exact ⟨div_nonneg P.hΛ.le P.hμ₁.le, le_rfl, le_rfl⟩

/-- The autonomous HBV vector field vanishes at the disease-free equilibrium `HBV.dfe P`. -/
theorem autoField_dfe (P : AutoParams) : autoField P (dfe P) = 0 := by
  ext i
  fin_cases i
  · change autoField P (dfe P) 0 = 0
    rw [autoField_apply_zero, dfe_zero, dfe_one, dfe_two, mul_div_cancel₀ _ P.hμ₁.ne']
    ring
  · change autoField P (dfe P) 1 = 0
    rw [autoField_apply_one, dfe_one, dfe_two]
    ring
  · change autoField P (dfe P) 2 = 0
    rw [autoField_apply_two, dfe_one, dfe_two]
    ring

/-- The **basic reproduction number**
`R₀ = (1 - η) β (Λ / μ₁) (1 - ε) p / ((μ₂ + q) μ₃)` of the autonomous HBV model. -/
noncomputable def basicReprodNum (P : AutoParams) : ℝ :=
  P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃)

/-- Defining equality for `HBV.basicReprodNum`. -/
theorem basicReprodNum_def (P : AutoParams) :
    basicReprodNum P = P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃) := by rfl

/-- Strict positivity of `HBV.basicReprodNum P`. -/
theorem basicReprodNum_pos (P : AutoParams) : 0 < basicReprodNum P := by
  rw [basicReprodNum_def]
  exact div_pos
    (mul_pos (mul_pos P.effBeta_pos (div_pos P.hΛ P.hμ₁)) P.effProd_pos)
    (mul_pos (add_pos P.hμ₂ P.hq) P.hμ₃)

/-- Clearing the denominator in `HBV.basicReprodNum P`:
`P.effBeta * (P.Λ / P.μ₁) * P.effProd = (P.μ₂ + P.q) * P.μ₃ * basicReprodNum P`. -/
theorem effBeta_mul_dfe_mul_effProd (P : AutoParams) :
    P.effBeta * (P.Λ / P.μ₁) * P.effProd = (P.μ₂ + P.q) * P.μ₃ * basicReprodNum P := by
  rw [basicReprodNum_def, mul_div_cancel₀ _ (mul_pos (add_pos P.hμ₂ P.hq) P.hμ₃).ne']

/-- First printed reproduction-number expression in the source paper, omitting the viral
production/clearance ratio `(1 - ε) p / μ₃`. -/
noncomputable def paperReprodNumOne (P : AutoParams) : ℝ :=
  P.effBeta * (P.Λ / P.μ₁) / (P.μ₂ + P.q)

/-- Defining equality for `HBV.paperReprodNumOne`. -/
theorem paperReprodNumOne_def (P : AutoParams) :
    paperReprodNumOne P = P.effBeta * (P.Λ / P.μ₁) / (P.μ₂ + P.q) := by rfl

/-- Second printed reproduction-number expression in the source paper. -/
noncomputable def paperReprodNumTwo (P : AutoParams) : ℝ :=
  P.Λ * P.β * P.p * (1 - P.ε) * (1 - P.η) / (P.μ₁ * P.μ₂ * (P.μ₁ + P.effProd))

/-- Defining equality for `HBV.paperReprodNumTwo`. -/
theorem paperReprodNumTwo_def (P : AutoParams) :
    paperReprodNumTwo P =
      P.Λ * P.β * P.p * (1 - P.ε) * (1 - P.η) / (P.μ₁ * P.μ₂ * (P.μ₁ + P.effProd)) := by rfl

/-! ## 2. True Endemic Equilibrium and Complete Equilibrium Classification -/

/-- The **true endemic equilibrium** `(x*, y*, z*)` of the autonomous HBV system, with
`x* = μ₃ (μ₂ + q) / (effBeta * effProd)`, `y* = (Λ - μ₁ x*) / μ₂`, and `z* = effProd y* / μ₃`. -/
noncomputable def endemicEq (P : AutoParams) : State :=
  let xb := P.μ₃ * (P.μ₂ + P.q) / (P.effBeta * P.effProd)
  let yb := (P.Λ - P.μ₁ * xb) / P.μ₂
  let zb := P.effProd * yb / P.μ₃
  mkState xb yb zb

/-- Defining equality for `HBV.endemicEq`. -/
theorem endemicEq_def (P : AutoParams) :
    endemicEq P =
      let xb := P.μ₃ * (P.μ₂ + P.q) / (P.effBeta * P.effProd)
      let yb := (P.Λ - P.μ₁ * xb) / P.μ₂
      let zb := P.effProd * yb / P.μ₃
      mkState xb yb zb := by rfl

/-- Uninfected-cell coordinate of `HBV.endemicEq P`. -/
@[simp, grind =]
theorem endemicEq_zero (P : AutoParams) :
    endemicEq P 0 = P.μ₃ * (P.μ₂ + P.q) / (P.effBeta * P.effProd) := by
  rw [endemicEq_def, mkState_zero]

/-- Infected-cell coordinate of `HBV.endemicEq P`. -/
@[simp, grind =]
theorem endemicEq_one (P : AutoParams) :
    endemicEq P 1 =
      (P.Λ - P.μ₁ * (P.μ₃ * (P.μ₂ + P.q) / (P.effBeta * P.effProd))) / P.μ₂ := by
  rw [endemicEq_def, mkState_one]

/-- Free-virus coordinate of `HBV.endemicEq P`. -/
@[simp, grind =]
theorem endemicEq_two (P : AutoParams) :
    endemicEq P 2 =
      P.effProd * ((P.Λ - P.μ₁ * (P.μ₃ * (P.μ₂ + P.q) / (P.effBeta * P.effProd))) / P.μ₂) /
        P.μ₃ := by
  rw [endemicEq_def, mkState_two]

/-- The uninfected-cell coordinate of `HBV.endemicEq P` equals `(Λ / μ₁) / R₀`. -/
theorem endemicEq_x_eq_dfe_div_R0 (P : AutoParams) :
    endemicEq P 0 = (P.Λ / P.μ₁) / basicReprodNum P := by
  rw [endemicEq_zero, basicReprodNum_def]
  have h1 := P.hμ₁.ne'
  have h2 := (add_pos P.hμ₂ P.hq).ne'
  have h3 := P.hμ₃.ne'
  have h4 := P.effBeta_pos.ne'
  have h5 := P.effProd_pos.ne'
  have h6 := P.hΛ.ne'
  field_simp

/-- The infected-cell coordinate of `HBV.endemicEq P` equals `(Λ / μ₂) * (1 - 1 / R₀)`. -/
theorem endemicEq_y_eq (P : AutoParams) :
    endemicEq P 1 = (P.Λ / P.μ₂) * (1 - 1 / basicReprodNum P) := by
  have hx := endemicEq_x_eq_dfe_div_R0 P
  rw [endemicEq_zero] at hx
  rw [endemicEq_one, hx]
  have h1 := P.hμ₁.ne'
  have h2 := P.hμ₂.ne'
  have hR := (basicReprodNum_pos P).ne'
  field_simp

/-- The free-virus coordinate of `HBV.endemicEq P` equals
`(effProd * Λ / (μ₂ * μ₃)) * (1 - 1 / R₀)`. -/
theorem endemicEq_z_eq (P : AutoParams) :
    endemicEq P 2 = (P.effProd * P.Λ / (P.μ₂ * P.μ₃)) * (1 - 1 / basicReprodNum P) := by
  have hy := endemicEq_y_eq P
  rw [endemicEq_one] at hy
  rw [endemicEq_two, hy]
  have h2 := P.hμ₂.ne'
  have h3 := P.hμ₃.ne'
  field_simp

/-- Exact expression for `P.effBeta * endemicEq P 2` in terms of `basicReprodNum P - 1`. -/
theorem effBeta_mul_endemicEq_two (P : AutoParams) :
    P.effBeta * endemicEq P 2 = (P.μ₁ * (P.μ₂ + P.q) / P.μ₂) * (basicReprodNum P - 1) := by
  rw [endemicEq_z_eq, basicReprodNum_def]
  have h1 := P.hμ₁.ne'
  have h2 := P.hμ₂.ne'
  have h3 := P.hμ₃.ne'
  have h4 := (add_pos P.hμ₂ P.hq).ne'
  have h5 := P.effBeta_pos.ne'
  have h6 := P.effProd_pos.ne'
  have h7 := P.hΛ.ne'
  field_simp

/-- The autonomous HBV vector field vanishes identically at `HBV.endemicEq P`. -/
theorem autoField_endemicEq (P : AutoParams) : autoField P (endemicEq P) = 0 := by
  have h1 := P.hμ₁.ne'
  have h2 := P.hμ₂.ne'
  have h3 := P.hμ₃.ne'
  have h4 := P.effBeta_pos.ne'
  have h5 := P.effProd_pos.ne'
  ext i
  fin_cases i
  · change autoField P (endemicEq P) 0 = 0
    rw [autoField_apply_zero, endemicEq_zero, endemicEq_one, endemicEq_two]
    field_simp
    ring
  · change autoField P (endemicEq P) 1 = 0
    rw [autoField_apply_one, endemicEq_zero, endemicEq_one, endemicEq_two]
    field_simp
    ring
  · change autoField P (endemicEq P) 2 = 0
    rw [autoField_apply_two, endemicEq_one, endemicEq_two]
    field_simp
    ring

/-- All three coordinates of `HBV.endemicEq P` are strictly positive if and only if `1 < R₀`. -/
theorem endemicEq_pos_iff (P : AutoParams) :
    (0 < endemicEq P 0 ∧ 0 < endemicEq P 1 ∧ 0 < endemicEq P 2) ↔ 1 < basicReprodNum P := by
  have hx : 0 < endemicEq P 0 := by
    rw [endemicEq_zero]
    exact div_pos (mul_pos P.hμ₃ (add_pos P.hμ₂ P.hq)) (mul_pos P.effBeta_pos P.effProd_pos)
  have hR := basicReprodNum_pos P
  have hy_iff : 0 < endemicEq P 1 ↔ 1 < basicReprodNum P := by
    rw [endemicEq_y_eq, mul_pos_iff_of_pos_left (div_pos P.hΛ P.hμ₂), sub_pos, div_lt_one hR]
  have hz_iff : 0 < endemicEq P 2 ↔ 1 < basicReprodNum P := by
    rw [endemicEq_z_eq,
      mul_pos_iff_of_pos_left (div_pos (mul_pos P.effProd_pos P.hΛ) (mul_pos P.hμ₂ P.hμ₃)),
      sub_pos, div_lt_one hR]
  exact ⟨fun h ↦ hy_iff.mp h.2.1, fun h ↦ ⟨hx, hy_iff.mpr h, hz_iff.mpr h⟩⟩

/-- The true endemic equilibrium `HBV.endemicEq P` lies in `ODE.nonnegOrthant (Fin 3)` if and
only if `1 ≤ R₀`. -/
theorem endemicEq_mem_nonnegOrthant_iff (P : AutoParams) :
    endemicEq P ∈ ODE.nonnegOrthant (Fin 3) ↔ 1 ≤ basicReprodNum P := by
  rw [mem_nonnegOrthant_iff_coords]
  have hx : 0 ≤ endemicEq P 0 := by
    rw [endemicEq_zero]
    exact div_nonneg (mul_nonneg P.hμ₃.le (add_pos P.hμ₂ P.hq).le)
      (mul_pos P.effBeta_pos P.effProd_pos).le
  have hR := basicReprodNum_pos P
  have hy_iff : 0 ≤ endemicEq P 1 ↔ 1 ≤ basicReprodNum P := by
    rw [endemicEq_y_eq, mul_nonneg_iff_of_pos_left (div_pos P.hΛ P.hμ₂), sub_nonneg,
      div_le_one hR]
  have hz_iff : 0 ≤ endemicEq P 2 ↔ 1 ≤ basicReprodNum P := by
    rw [endemicEq_z_eq,
      mul_nonneg_iff_of_pos_left (div_pos (mul_pos P.effProd_pos P.hΛ) (mul_pos P.hμ₂ P.hμ₃)),
      sub_nonneg, div_le_one hR]
  exact ⟨fun h ↦ hy_iff.mp h.2.1, fun h ↦ ⟨hx, hy_iff.mpr h, hz_iff.mpr h⟩⟩

/-- `HBV.endemicEq P` coincides with `HBV.dfe P` if and only if `R₀ = 1`. -/
theorem endemicEq_eq_dfe_iff (P : AutoParams) :
    endemicEq P = dfe P ↔ basicReprodNum P = 1 := by
  have hR := basicReprodNum_pos P
  have hx0 : P.Λ / P.μ₁ ≠ 0 := (div_pos P.hΛ P.hμ₁).ne'
  constructor
  · intro heq
    have hc0 : endemicEq P 0 = dfe P 0 := congrArg (fun v : State ↦ v 0) heq
    rw [endemicEq_x_eq_dfe_div_R0, dfe_zero] at hc0
    exact (div_eq_iff hR.ne').mp hc0 |>.symm |> fun h ↦
      mul_left_cancel₀ hx0 (by linarith)
  · intro h1
    ext i
    fin_cases i
    · change endemicEq P 0 = dfe P 0
      rw [endemicEq_x_eq_dfe_div_R0, dfe_zero, h1, div_one]
    · change endemicEq P 1 = dfe P 1
      rw [endemicEq_y_eq, dfe_one, h1, div_one, sub_self, mul_zero]
    · change endemicEq P 2 = dfe P 2
      rw [endemicEq_z_eq, dfe_two, h1, div_one, sub_self, mul_zero]

/-- **Complete classification of equilibria in `ℝ³`**: a state `u : State` is an equilibrium of
`HBV.autoField P` if and only if `u = HBV.dfe P` or `u = HBV.endemicEq P`. -/
theorem autoField_eq_zero_iff (P : AutoParams) (u : State) :
    autoField P u = 0 ↔ u = dfe P ∨ u = endemicEq P := by
  constructor
  · intro hu
    have hc0 : autoField P u 0 = 0 := congrArg (fun v : State ↦ v 0) hu
    have hc1 : autoField P u 1 = 0 := congrArg (fun v : State ↦ v 1) hu
    have hc2 : autoField P u 2 = 0 := congrArg (fun v : State ↦ v 2) hu
    rw [autoField_apply_zero] at hc0
    rw [autoField_apply_one] at hc1
    rw [autoField_apply_two] at hc2
    have hz : u 2 = P.effProd * u 1 / P.μ₃ := by
      have h3 := P.hμ₃.ne'
      field_simp
      linarith
    have hfac : u 1 * (P.effBeta * P.effProd * u 0 - (P.μ₂ + P.q) * P.μ₃) = 0 := by
      rw [hz] at hc1
      have h3 := P.hμ₃.ne'
      have hmul :
          P.μ₃ * (P.effBeta * u 0 * (P.effProd * u 1 / P.μ₃) - P.μ₂ * u 1 - P.q * u 1) =
            0 := by rw [hc1, mul_zero]
      field_simp at hmul
      linarith
    rcases mul_eq_zero.mp hfac with hy0 | hx_eq
    · left
      have hz0 : u 2 = 0 := by rw [hz, hy0, mul_zero, zero_div]
      have hx0 : u 0 = P.Λ / P.μ₁ := by
        rw [hy0, hz0, mul_zero, mul_zero, sub_zero, add_zero] at hc0
        have h1 := P.hμ₁.ne'
        field_simp
        linarith
      ext i
      fin_cases i
      · exact hx0.trans (dfe_zero P).symm
      · exact hy0.trans (dfe_one P).symm
      · exact hz0.trans (dfe_two P).symm
    · right
      have hx_e : u 0 = endemicEq P 0 := by
        rw [endemicEq_zero]
        have heb := P.effBeta_pos.ne'
        have hep := P.effProd_pos.ne'
        field_simp
        linarith
      have hy_e : u 1 = endemicEq P 1 := by
        rw [endemicEq_one, ← endemicEq_zero, ← hx_e]
        have hsum : P.Λ - P.μ₁ * u 0 - P.μ₂ * u 1 = 0 := by linarith
        have h2 := P.hμ₂.ne'
        field_simp
        linarith
      have hz_e : u 2 = endemicEq P 2 := by
        rw [endemicEq_two, ← endemicEq_one, ← hy_e, hz]
      ext i
      fin_cases i
      · exact hx_e
      · exact hy_e
      · exact hz_e
  · rintro (rfl | rfl)
    · exact autoField_dfe P
    · exact autoField_endemicEq P

/-- When `R₀ ≤ 1`, the disease-free equilibrium `HBV.dfe P` is the unique equilibrium of
`HBV.autoField P` in `ODE.nonnegOrthant (Fin 3)`. -/
theorem eq_dfe_of_autoField_eq_zero_of_reprod_le_one (P : AutoParams)
    (hR : basicReprodNum P ≤ 1) {u : State} (hu : u ∈ ODE.nonnegOrthant (Fin 3)) :
    autoField P u = 0 ↔ u = dfe P := by
  constructor
  · intro hzero
    rcases (autoField_eq_zero_iff P u).mp hzero with rfl | rfl
    · rfl
    · have hge : 1 ≤ basicReprodNum P := (endemicEq_mem_nonnegOrthant_iff P).mp hu
      exact (endemicEq_eq_dfe_iff P).mpr (le_antisymm hR hge)
  · rintro rfl
    exact autoField_dfe P

/-! ### Erratum Disproof: Printed Endemic Equilibrium Formula -/

/-- The printed endemic equilibrium formula in the source paper (swapping `p` and `q` and
misplacing `μ₁` and `μ₂`). -/
noncomputable def paperEndemicEq (P : AutoParams) : State :=
  mkState
    (P.μ₁ * P.μ₃ * (P.μ₂ + P.p) / (P.q * P.β * P.μ₂ * (1 - P.η) * (1 - P.ε)))
    (P.Λ / P.μ₂ - P.μ₁ * P.μ₃ * (P.μ₂ + P.p) / (P.q * P.β * P.μ₂ * (1 - P.η) * (1 - P.ε)))
    (P.q * P.Λ * (1 - P.ε) / (P.μ₂ * P.μ₃) - P.μ₁ * (P.μ₂ + P.p) / (P.β * P.μ₂ * (1 - P.η)))

/-- Defining equality for `HBV.paperEndemicEq`. -/
theorem paperEndemicEq_def (P : AutoParams) :
    paperEndemicEq P =
      mkState
        (P.μ₁ * P.μ₃ * (P.μ₂ + P.p) / (P.q * P.β * P.μ₂ * (1 - P.η) * (1 - P.ε)))
        (P.Λ / P.μ₂ - P.μ₁ * P.μ₃ * (P.μ₂ + P.p) / (P.q * P.β * P.μ₂ * (1 - P.η) * (1 - P.ε)))
        (P.q * P.Λ * (1 - P.ε) / (P.μ₂ * P.μ₃) -
          P.μ₁ * (P.μ₂ + P.p) / (P.β * P.μ₂ * (1 - P.η))) := by rfl

/-- First coordinate of `HBV.paperEndemicEq P`. -/
@[simp, grind =]
theorem paperEndemicEq_zero (P : AutoParams) :
    paperEndemicEq P 0 =
      P.μ₁ * P.μ₃ * (P.μ₂ + P.p) / (P.q * P.β * P.μ₂ * (1 - P.η) * (1 - P.ε)) := by
  rw [paperEndemicEq_def, mkState_zero]

/-- Second coordinate of `HBV.paperEndemicEq P`. -/
@[simp, grind =]
theorem paperEndemicEq_one (P : AutoParams) :
    paperEndemicEq P 1 =
      P.Λ / P.μ₂ -
        P.μ₁ * P.μ₃ * (P.μ₂ + P.p) / (P.q * P.β * P.μ₂ * (1 - P.η) * (1 - P.ε)) := by
  rw [paperEndemicEq_def, mkState_one]

/-- Third coordinate of `HBV.paperEndemicEq P`. -/
@[simp, grind =]
theorem paperEndemicEq_two (P : AutoParams) :
    paperEndemicEq P 2 =
      P.q * P.Λ * (1 - P.ε) / (P.μ₂ * P.μ₃) -
        P.μ₁ * (P.μ₂ + P.p) / (P.β * P.μ₂ * (1 - P.η)) := by
  rw [paperEndemicEq_def, mkState_two]

/-- **Counterexample to the paper's printed endemic equilibrium formula**: there exists a valid
biological parameter tuple `P` with `1 < basicReprodNum P` and
`paperEndemicEq P ∈ ODE.nonnegOrthant (Fin 3)` such that `autoField P (paperEndemicEq P) ≠ 0`. -/
theorem counterexample_paperEndemicEq_not_equilibrium :
    ∃ P : AutoParams, 1 < basicReprodNum P ∧
      paperEndemicEq P ∈ ODE.nonnegOrthant (Fin 3) ∧
      autoField P (paperEndemicEq P) ≠ 0 := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1, β := 1, η := 1 / 2, ε := 1 / 2, p := 2, q := 1, Λ := 20
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]
    norm_num [P]
  · rw [mem_nonnegOrthant_iff_coords, paperEndemicEq_zero, paperEndemicEq_one, paperEndemicEq_two]
    norm_num [P]
  · intro h0
    have h2 : autoField P (paperEndemicEq P) 2 = 0 := congrArg (fun v : State ↦ v 2) h0
    rw [autoField_apply_two, paperEndemicEq_one, paperEndemicEq_two, Params.effProd_def] at h2
    norm_num [P] at h2

/-! ## 3. Exact Jacobian Matrix, Fréchet Derivative, and DFE Jacobian Erratum -/

/-- Exact `3 × 3` Jacobian matrix `J(u)` of the autonomous HBV vector field `HBV.autoField P` at
`u : HBV.State`. -/
noncomputable def jacobianMatrix (P : AutoParams) (u : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -P.μ₁ - P.effBeta * u 2
    | 0, 1 => P.q
    | 0, 2 => -P.effBeta * u 0
    | 1, 0 => P.effBeta * u 2
    | 1, 1 => -(P.μ₂ + P.q)
    | 1, 2 => P.effBeta * u 0
    | 2, 0 => 0
    | 2, 1 => P.effProd
    | 2, 2 => -P.μ₃

/-- Defining equality for `HBV.jacobianMatrix`. -/
theorem jacobianMatrix_def (P : AutoParams) (u : State) :
    jacobianMatrix P u = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -P.μ₁ - P.effBeta * u 2
      | 0, 1 => P.q
      | 0, 2 => -P.effBeta * u 0
      | 1, 0 => P.effBeta * u 2
      | 1, 1 => -(P.μ₂ + P.q)
      | 1, 2 => P.effBeta * u 0
      | 2, 0 => 0
      | 2, 1 => P.effProd
      | 2, 2 => -P.μ₃ := by rfl

/-- `(0, 0)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_zero_zero (P : AutoParams) (u : State) :
    jacobianMatrix P u 0 0 = -P.μ₁ - P.effBeta * u 2 := by rw [jacobianMatrix_def]; rfl
/-- `(0, 1)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_zero_one (P : AutoParams) (u : State) :
    jacobianMatrix P u 0 1 = P.q := by rw [jacobianMatrix_def]; rfl
/-- `(0, 2)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_zero_two (P : AutoParams) (u : State) :
    jacobianMatrix P u 0 2 = -P.effBeta * u 0 := by rw [jacobianMatrix_def]; rfl
/-- `(1, 0)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_one_zero (P : AutoParams) (u : State) :
    jacobianMatrix P u 1 0 = P.effBeta * u 2 := by rw [jacobianMatrix_def]; rfl
/-- `(1, 1)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_one_one (P : AutoParams) (u : State) :
    jacobianMatrix P u 1 1 = -(P.μ₂ + P.q) := by rw [jacobianMatrix_def]; rfl
/-- `(1, 2)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_one_two (P : AutoParams) (u : State) :
    jacobianMatrix P u 1 2 = P.effBeta * u 0 := by rw [jacobianMatrix_def]; rfl
/-- `(2, 0)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_two_zero (P : AutoParams) (u : State) :
    jacobianMatrix P u 2 0 = 0 := by rw [jacobianMatrix_def]; rfl
/-- `(2, 1)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_two_one (P : AutoParams) (u : State) :
    jacobianMatrix P u 2 1 = P.effProd := by rw [jacobianMatrix_def]; rfl
/-- `(2, 2)` entry of `HBV.jacobianMatrix P u`. -/
@[simp, grind =] theorem jacobianMatrix_two_two (P : AutoParams) (u : State) :
    jacobianMatrix P u 2 2 = -P.μ₃ := by rw [jacobianMatrix_def]; rfl

private lemma euclidean_clm_apply_coord (M : Matrix (Fin 3) (Fin 3) ℝ) (h : State) (i : Fin 3) :
    (((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap M.mulVecLin).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)) h) i =
      M i 0 * h 0 + M i 1 * h 1 + M i 2 * h 2 := by
  change (M *ᵥ ((EuclideanSpace.equiv (Fin 3) ℝ) h)) i = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rfl

/-- **Exact Fréchet derivative of `HBV.autoField P`**: at every `u : HBV.State`, the derivative
equals the conjugation of `HBV.jacobianMatrix P u` across `EuclideanSpace.equiv (Fin 3) ℝ`. -/
theorem hasFDerivAt_autoField (P : AutoParams) (u : State) :
    HasFDerivAt (autoField P)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (jacobianMatrix P u).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap))
      u := by
  let L : State →L[ℝ] State :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap (jacobianMatrix P u).mulVecLin).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)
  change HasFDerivAt (autoField P) L u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let c : ℝ := 2 * P.effBeta + 1
  have hc : 0 < c := by have := P.effBeta_pos.le; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : State) (div_pos hε hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  set w : State := autoField P (u + h) - autoField P u - L h
  have hw0 : w 0 = -P.effBeta * (h 0 * h 2) := by
    simp only [w, PiLp.sub_apply, autoField_apply_zero, PiLp.add_apply]
    rw [euclidean_clm_apply_coord]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_zero_two]
    ring
  have hw1 : w 1 = P.effBeta * (h 0 * h 2) := by
    simp only [w, PiLp.sub_apply, autoField_apply_one, PiLp.add_apply]
    rw [euclidean_clm_apply_coord]
    simp only [jacobianMatrix_one_zero, jacobianMatrix_one_one, jacobianMatrix_one_two]
    ring
  have hw2 : w 2 = 0 := by
    simp only [w, PiLp.sub_apply, autoField_apply_two, PiLp.add_apply]
    rw [euclidean_clm_apply_coord]
    simp only [jacobianMatrix_two_zero, jacobianMatrix_two_one, jacobianMatrix_two_two]
    ring
  have hnorm_w : ‖w‖ ≤ 2 * P.effBeta * ‖h‖ * ‖h‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by linarith [P.effBeta_pos.le])
      (norm_nonneg h)) (norm_nonneg h))
    rw [norm_sq_state, hw0, hw1, hw2]
    have h0 : |h 0| ≤ ‖h‖ := abs_coord_le_norm h 0
    have h2 : |h 2| ≤ ‖h‖ := abs_coord_le_norm h 2
    have hmul : |h 0 * h 2| ≤ ‖h‖ * ‖h‖ := by
      rw [abs_mul]
      exact mul_le_mul h0 h2 (abs_nonneg _) (norm_nonneg _)
    have hsq : (h 0 * h 2) ^ 2 ≤ (‖h‖ * ‖h‖) ^ 2 := by
      rw [← sq_abs (h 0 * h 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
    have hpe : 0 ≤ P.effBeta ^ 2 := sq_nonneg _
    nlinarith
  have hlt : c * ‖h‖ ≤ ε := (mul_le_mul_of_nonneg_left hh.le hc.le).trans_eq
    (mul_div_cancel₀ ε hc.ne')
  calc ‖w‖ ≤ 2 * P.effBeta * ‖h‖ * ‖h‖ := hnorm_w
    _ ≤ c * ‖h‖ * ‖h‖ := by
        have hnn : 0 ≤ ‖h‖ * ‖h‖ := mul_nonneg (norm_nonneg h) (norm_nonneg h)
        nlinarith [show 2 * P.effBeta ≤ c by dsimp [c]; linarith]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg h)

/-- Conjugation across `EuclideanSpace.equiv (Fin 3) ℝ` preserves Hurwitz stability between
`M : Matrix (Fin 3) (Fin 3) ℝ` and the corresponding `State →L[ℝ] State` operator. -/
theorem isHurwitzStable_jacobianCLM_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap M.mulVecLin).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)).IsHurwitzStable ↔
      M.IsHurwitzStable := by
  have h1 := ContinuousLinearMap.isHurwitzStable_conj_iff
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (LinearMap.toContinuousLinearMap M.mulVecLin)
  rw [Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff] at h1
  exact h1

/-! ### Erratum Disproof: Printed DFE Jacobian Matrix -/

/-- The printed disease-free Jacobian matrix in the source paper, which replaces the `(0, 2)`
and `(1, 2)` entries `∓(1 - η) β (Λ / μ₁)` with `0`. -/
noncomputable def paperDFEJacobian (P : AutoParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -P.μ₁
    | 0, 1 => P.q
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => -(P.μ₂ + P.q)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => P.effProd
    | 2, 2 => -P.μ₃

/-- Defining equality for `HBV.paperDFEJacobian`. -/
theorem paperDFEJacobian_def (P : AutoParams) :
    paperDFEJacobian P = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -P.μ₁
      | 0, 1 => P.q
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => -(P.μ₂ + P.q)
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => P.effProd
      | 2, 2 => -P.μ₃ := by rfl

/-- `(0, 0)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_zero_zero (P : AutoParams) :
    paperDFEJacobian P 0 0 = -P.μ₁ := by rw [paperDFEJacobian_def]; rfl
/-- `(0, 1)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_zero_one (P : AutoParams) :
    paperDFEJacobian P 0 1 = P.q := by rw [paperDFEJacobian_def]; rfl
/-- `(0, 2)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_zero_two (P : AutoParams) :
    paperDFEJacobian P 0 2 = 0 := by rw [paperDFEJacobian_def]; rfl
/-- `(1, 0)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_one_zero (P : AutoParams) :
    paperDFEJacobian P 1 0 = 0 := by rw [paperDFEJacobian_def]; rfl
/-- `(1, 1)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_one_one (P : AutoParams) :
    paperDFEJacobian P 1 1 = -(P.μ₂ + P.q) := by rw [paperDFEJacobian_def]; rfl
/-- `(1, 2)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_one_two (P : AutoParams) :
    paperDFEJacobian P 1 2 = 0 := by rw [paperDFEJacobian_def]; rfl
/-- `(2, 0)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_two_zero (P : AutoParams) :
    paperDFEJacobian P 2 0 = 0 := by rw [paperDFEJacobian_def]; rfl
/-- `(2, 1)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_two_one (P : AutoParams) :
    paperDFEJacobian P 2 1 = P.effProd := by rw [paperDFEJacobian_def]; rfl
/-- `(2, 2)` entry of `HBV.paperDFEJacobian P`. -/
@[simp, grind =] theorem paperDFEJacobian_two_two (P : AutoParams) :
    paperDFEJacobian P 2 2 = -P.μ₃ := by rw [paperDFEJacobian_def]; rfl

/-- For every `P : AutoParams`, `HBV.paperDFEJacobian P` differs from the true DFE Jacobian
`HBV.jacobianMatrix P (HBV.dfe P)` in both `(0, 2)` and `(1, 2)`. -/
theorem paperDFEJacobian_ne_jacobianMatrix_dfe (P : AutoParams) :
    paperDFEJacobian P ≠ jacobianMatrix P (dfe P) ∧
      paperDFEJacobian P 0 2 ≠ jacobianMatrix P (dfe P) 0 2 ∧
      paperDFEJacobian P 1 2 ≠ jacobianMatrix P (dfe P) 1 2 := by
  have hpos : 0 < P.effBeta * (P.Λ / P.μ₁) := mul_pos P.effBeta_pos (div_pos P.hΛ P.hμ₁)
  have h02 : paperDFEJacobian P 0 2 ≠ jacobianMatrix P (dfe P) 0 2 := by
    rw [paperDFEJacobian_zero_two, jacobianMatrix_zero_two, dfe_zero]
    linarith
  have h12 : paperDFEJacobian P 1 2 ≠ jacobianMatrix P (dfe P) 1 2 := by
    rw [paperDFEJacobian_one_two, jacobianMatrix_one_two, dfe_zero]
    linarith
  exact ⟨fun h ↦ h02 (congrFun (congrFun h 0) 2), h02, h12⟩

/-- The paper's printed DFE Jacobian `HBV.paperDFEJacobian P` is unconditionally Hurwitz stable
for every parameter choice `P : AutoParams`. -/
theorem paperDFEJacobian_always_isHurwitzStable (P : AutoParams) :
    (paperDFEJacobian P).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  rw [Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [paperDFEJacobian_zero_zero, paperDFEJacobian_zero_one, paperDFEJacobian_zero_two,
    paperDFEJacobian_one_zero, paperDFEJacobian_one_one, paperDFEJacobian_one_two,
    paperDFEJacobian_two_zero, paperDFEJacobian_two_one, paperDFEJacobian_two_two]
  have hμ₁ := P.hμ₁
  have hμ₂ := P.hμ₂
  have hμ₃ := P.hμ₃
  have hq := P.hq
  refine ⟨by linarith, by nlinarith,
    by linarith [mul_pos (mul_pos hμ₁ (add_pos hμ₂ hq)) hμ₃], ?_⟩
  nlinarith [mul_pos hμ₁ hμ₃, mul_pos hμ₁ (add_pos hμ₂ hq), mul_pos hμ₃ (add_pos hμ₂ hq)]

end HBV

end Papers.arxiv_2305_08210

end
