module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Soboleva, Alice Hoover, Melinda
   Koelling, "Meeting Energy Needs by Balancing Cost and Sustainability through Linear
   Programming", arXiv:2311.15820v1, https://arxiv.org/abs/2311.15820. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nuclear and Geothermal Three-Source Linear Programs and Parametric Space Sensitivity

This module formalizes under standard Lean axioms the three-source time-of-day linear programming
models incorporating nuclear energy and geothermal energy alongside wind and solar energy, together
with full parametric land-space sensitivity over `S ≥ 0`:

1. **Nuclear three-source linear programs (printed mandatory-SMR, optional, semi-continuous
   disjunctive, and reduced-space)**: exact inequality-form carriers over `Fin 3 → ℝ`, primal and
   dual optimality certificates, uniqueness of primal optimal mixes, infimal objective values, and
   comparison of the direct wind-pad footprint against total wind-farm project area.
2. **Complete parametric space sensitivity (`0 ≤ S`)**: exact rational breakpoints
   `model7SolarThreshold = 6383713937304 / 1741` and
   `model7ZeroNuclearThreshold = 145764031660933432 / 5920983`, closed-form three-regime
   piecewise-linear optimal trajectory `model7ParamOpt S`, uniqueness of `model7ParamOpt S` for
   every `S ≥ 0`, monotonicity of optimal wind and solar generation, strict antitonicity of nuclear
   generation on `[0, model7ZeroNuclearThreshold]`, and exact zero-nuclear threshold equivalence.
3. **Geothermal three-source linear programs (printed objective, levelized-cost objective, and
   evening prose-coefficient variant)**: primal–dual optimality and uniqueness for both the printed
   objective (`73.7 x₁ + 55.8 x₂ + 39.61 x₄`, uniquely minimized by pure geothermal `(0, 0,
   28600000)`) and the levelized cost objective (`37.80 x₁ + 58.62 x₂ + 39.61 x₄`, uniquely
   minimized by the mixed wind–geothermal vector `(9307200000 / 1741, 0, 38907608000 / 1741)` with
   zero solar and strictly lower cost than the wind–solar optimum, as well as under the `0.2083`
   evening prose coefficient).

## Main declarations

- Nuclear model data and carriers: `model7Cost`, `model7BaseMatrix`, `model7ParamRhs`,
  `model7PrintedMatrix`, `model7PrintedRhs`, `isIneqPrimalFeasible_model7Base_iff`,
  `isIneqPrimalFeasible_model7Printed_iff`.
- Printed mandatory-SMR vs optional/disjunctive nuclear optima: `model7PrintedOpt`,
  `model7PrintedDualOpt`, `model7Printed_nuclear_pos`, `isIneqDualOptimal_model7PrintedDualOpt`,
  `isIneqPrimalOptimal_model7Printed_iff`, `sInf_model7Printed_eq`, `model7RelaxedOpt`,
  `model7RelaxedDualOpt`, `isIneqDualOptimal_model7RelaxedDualOpt`,
  `isIneqPrimalOptimal_model7Relaxed_iff`, `sInf_model7Relaxed_eq`,
  `model7Disjunctive_optimal_iff`.
- Parametric space sensitivity (`0 ≤ S`) and reduced-space analysis (`S = 205898600`):
  `model7SolarThreshold`, `model7ZeroNuclearThreshold`, `model7ParamOpt`, `model7ParamDualOpt`,
  `isIneqDualOptimal_model7ParamDualOpt`, `isIneqPrimalOptimal_model7Param_iff`,
  `monotoneOn_model7ParamOpt_wind`, `monotoneOn_model7ParamOpt_solar`,
  `strictAntiOn_model7ParamOpt_nuclear`, `antitoneOn_model7ParamOpt_nuclear`,
  `model7ParamOpt_nuclear_eq_zero_iff`, `model7Param_nuclear_zero_feasible_iff`,
  `model7Reduced_infeasible_of_nuclear_zero`, `table9Vec`, `table9Vec_not_feasible_model7Reduced`,
  `table9Vec_direct_footprint_bounds`, `model7ReducedOpt`, `model7ReducedDualOpt`,
  `model7ReducedPrintedRhs`, `isIneqPrimalOptimal_model7Reduced_iff`,
  `isIneqPrimalOptimal_model7ReducedPrinted_iff`, `sInf_model7Reduced_eq`,
  `model7ReducedOpt_overproduction`.
- Geothermal three-source models: `model8Matrix`, `model8Rhs`, `isIneqPrimalFeasible_model8_iff`,
  `model8PrintedCost`, `model8PrintedOpt`, `model8PrintedDualOpt`,
  `isIneqDualOptimal_model8PrintedDualOpt`, `isIneqPrimalOptimal_model8Printed_iff`,
  `sInf_model8Printed_eq`, `model8Cost`, `model8Opt`, `model8DualOpt`,
  `isIneqDualOptimal_model8DualOpt`, `isIneqPrimalOptimal_model8_iff`, `sInf_model8_eq`,
  `model8Opt_mix_properties`, `model8Opt_comparison_model7RelaxedOpt`,
  `model8EveningProseMatrix`, `model8EveningProseOpt`, `model8EveningProseDualOpt`,
  `isIneqPrimalOptimal_model8EveningProse_iff`, `model8EveningProseOpt_mix_and_cost_lt`.

## Source correspondence

Source paper: `arXiv:2311.15820v1`:
- `\label{section_7_nuclear}`, `\label{space_nuclear}`: nuclear generation parameters,
  constant 24-hour time-slot split (`0.29`, `0.50`, `0.21`), lifecycle emissions (`49,000`
  g CO₂/MWh), capital cost (`70.8` USD/MWh), land footprint (`3.23` ft²/MWh), and single-SMR
  annual output (`2,628,000` MWh) in `model7BaseMatrix` and `model7PrintedMatrix`.
- `\label{section_7_linear_program_model}`,
  `\label{minimum_nuclear}`: `model7Cost`, `model7BaseMatrix`, `model7ParamRhs`,
  `model7PrintedMatrix`, `model7PrintedRhs`, `isIneqPrimalFeasible_model7Base_iff`, and
  `isIneqPrimalFeasible_model7Printed_iff`.
- `\label{section_7_results}`,
  `\label{tab:nuclear_results}`: `model7Printed_nuclear_pos`,
  `isIneqPrimalOptimal_model7Printed_iff`, `isIneqPrimalOptimal_model7Relaxed_iff`,
  `model7Disjunctive_optimal_iff`, `model7Reduced_infeasible_of_nuclear_zero`,
  `table9Vec_not_feasible_model7Reduced`, `table9Vec_direct_footprint_bounds`,
  `isIneqPrimalOptimal_model7Reduced_iff`, `isIneqPrimalOptimal_model7Param_iff`,
  `monotoneOn_model7ParamOpt_wind`, `monotoneOn_model7ParamOpt_solar`,
  `strictAntiOn_model7ParamOpt_nuclear`, `antitoneOn_model7ParamOpt_nuclear`, and
  `model7ParamOpt_nuclear_eq_zero_iff`.
- `\label{section_8_geothermal}`,
  `\label{section_8_geothermal_energy_production_daytime}`: geothermal emissions (`38,000`
  g CO₂/MWh), land footprint (`9.6875` ft²/MWh), and constant-output diurnal coefficients
  (`0.2916`, `0.5`, and `0.21` / prose `0.2083`) in `model8Matrix` and `model8EveningProseMatrix`.
- `\label{section_8_linear_program_model}`, `\label{space_geothermal}`: `model8Matrix`, `model8Rhs`,
  `model8PrintedCost`, `model8Cost`, and `isIneqPrimalFeasible_model8_iff`.
- `\label{section_8_results}`, `\label{tab:geothermal_results}`:
  `isIneqPrimalOptimal_model8Printed_iff`, `isIneqPrimalOptimal_model8_iff`,
  `isIneqDualOptimal_model8DualOpt`, `sInf_model8_eq`, `model8Opt_mix_properties`,
  `model8Opt_comparison_model7RelaxedOpt`, and `isIneqPrimalOptimal_model8EveningProse_iff`.

## Formalization Notes

1. In `\label{section_7_linear_program_model}`, inequality `\label{minimum_nuclear}`
   (`2,628,000 ≤ x₃`) imposes a strictly positive mandatory nuclear floor on every feasible point
   (`model7Printed_nuclear_pos`), yielding unique optimum `model7PrintedOpt` with minimum cost
   `2564006797499600 / 1973661` (`isIneqPrimalOptimal_model7Printed_iff`). Treating the SMR bound
   conditionally (`0 ≤ x₃`, or semi-continuously as `x₃ = 0 ∨ 2,628,000 ≤ x₃`) yields unique
   optimum `model7RelaxedOpt` with `x₃ = 0` (`isIneqPrimalOptimal_model7Relaxed_iff`,
   `model7Disjunctive_optimal_iff`), matching the wind–solar optimum described in
   `\label{section_7_results}`.
2. In Table `\label{tab:nuclear_results}`, the reported vector `(25821247, 2190438, 2628000)`
   evaluates wind ground space using the `7.46 ft^2/MWh` direct turbine-pad footprint rather than
   the `1065.6 ft^2/MWh` total wind-farm project footprint written in
   `\label{section_7_space_new_nuclear}` (`table9Vec_not_feasible_model7Reduced`,
   `table9Vec_direct_footprint_bounds`); under `\label{section_7_space_new_nuclear}`, the unique
   optimal solution is `model7ReducedOpt` (`isIneqPrimalOptimal_model7Reduced_iff`).
3. In `\label{section_8_linear_program_model}`, the printed objective
   `73.7 x₁ + 55.8 x₂ + 39.61 x₄` has unique optimum `(0, 0, 28600000)` using pure geothermal
   (`isIneqPrimalOptimal_model8Printed_iff`), whereas using the levelized cost coefficients
   `37.80 x₁ + 58.62 x₂ + 39.61 x₄` (consistent with the wind cost entry in Table
   `\label{tab:geothermal_results}`) yields the unique mixed wind–geothermal optimum
   `model8Opt = (9307200000 / 1741, 0, 38907608000 / 1741)` with zero solar and lowest time-of-day
   cost `1892942512880 / 1741` (`isIneqPrimalOptimal_model8_iff`, and similarly
   `isIneqPrimalOptimal_model8EveningProse_iff` under the `0.2083` evening coefficient from
   `\label{section_8_geothermal_energy_production_daytime}`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_15820

/-! ### Internal finite-index, piecewise-linear, and primal–dual uniqueness helpers -/

private lemma sum_fin3 (f : Fin 3 → ℝ) : ∑ j : Fin 3, f j = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) = _
  ring

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) = _
  ring

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma forall_fin6 {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin7 {P : Fin 7 → Prop} :
    (∀ i : Fin 7, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma monotone_piecewise3 {a b c₃ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hab : a ≤ b) (hglue1 : f₁ a = f₂ a) (hglue2 : f₂ b = c₃)
    (hf1 : Monotone f₁) (hf2 : Monotone f₂) :
    Monotone (fun S ↦ if S ≤ a then f₁ S else if S ≤ b then f₂ S else c₃) := by
  intro S₁ S₂ hle
  by_cases h1 : S₁ ≤ a <;> by_cases h2 : S₁ ≤ b <;>
    by_cases h3 : S₂ ≤ a <;> by_cases h4 : S₂ ≤ b <;>
    simp only [h1, h2, h3, h4, ↓reduceIte]
  all_goals try linarith
  · exact hf1 hle
  · exact (hf1 h1).trans (hglue1.trans_le (hf2 (le_of_not_ge h3)))
  · exact (hf1 h1).trans (hglue1.trans_le ((hf2 hab).trans_eq hglue2))
  · exact hf2 hle
  · exact (hf2 h2).trans_eq hglue2

private lemma primalDual_cert {m : Type*} [Fintype m]
    {A : Matrix m (Fin 3) ℝ} {b : m → ℝ} {c x₀ : Fin 3 → ℝ} {y₀ : m → ℝ}
    (hx₀ : LinearProgramming.IsIneqPrimalFeasible A b x₀)
    (hy₀ : LinearProgramming.IsIneqDualFeasible A c y₀)
    (hgap : c ⬝ᵥ x₀ = b ⬝ᵥ y₀)
    (huniq : ∀ x : Fin 3 → ℝ,
      (∀ j, (c j - (Aᵀ *ᵥ y₀) j) * x j = 0) →
      (∀ i, ((A *ᵥ x) i - b i) * y₀ i = 0) → x = x₀) :
    LinearProgramming.IsIneqDualOptimal A b c y₀ ∧
      (∀ x, LinearProgramming.IsIneqPrimalOptimal A b c x ↔ x = x₀) := by
  have hx₀_opt : LinearProgramming.IsIneqPrimalOptimal A b c x₀ :=
    LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq.mpr ⟨hx₀, y₀, hy₀, hgap⟩
  refine ⟨⟨hy₀, fun y' hy' ↦ (LinearProgramming.ineq_weak_duality hx₀ hy').trans_eq hgap⟩,
    fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ h ▸ hx₀_opt⟩⟩
  have hcx : c ⬝ᵥ x = b ⬝ᵥ y₀ :=
    (le_antisymm (hx.le_dotProduct hx₀) (hx₀_opt.le_dotProduct hx.isIneqPrimalFeasible)).trans hgap
  obtain ⟨hcs1, hcs2⟩ :=
    (LinearProgramming.ineq_complementary_slackness_iff hx.isIneqPrimalFeasible hy₀).mp hcx
  exact huniq x (fun j ↦ by simpa only [LinearProgramming.dualSlack_apply] using hcs1 j) hcs2

private lemma sInf_eq_of_opt {m : Type*}
    {A : Matrix m (Fin 3) ℝ} {b : m → ℝ} {c x₀ : Fin 3 → ℝ} {v : ℝ}
    (hx₀ : LinearProgramming.IsIneqPrimalOptimal A b c x₀) (hv : c ⬝ᵥ x₀ = v) :
    sInf ((c ⬝ᵥ ·) '' {x : Fin 3 → ℝ | LinearProgramming.IsIneqPrimalFeasible A b x}) = v := by
  rw [← hx₀.dotProduct_eq_sInf, hv]

/-! ### Nuclear three-source linear program: carriers and coordinate characterizations -/

/-- Levelized cost vector `(37.80, 58.62, 96.2)` (in USD/MWh) for annual wind (`0`), solar (`1`),
and nuclear (`2`) generation. -/
def model7Cost : Fin 3 → ℝ := fun j ↦ match j.1 with | 0 => 37.80 | 1 => 58.62 | _ => 96.2

lemma model7Cost_def :
    model7Cost = fun j : Fin 3 ↦ match j.1 with | 0 => 37.80 | 1 => 58.62 | _ => 96.2 := rfl

@[simp, grind =] lemma model7Cost_apply_zero : model7Cost 0 = 37.80 := rfl
@[simp, grind =] lemma model7Cost_apply_one : model7Cost 1 = 58.62 := rfl
@[simp, grind =] lemma model7Cost_apply_two : model7Cost 2 = 96.2 := rfl

/-- Explicit expansion of the nuclear three-source objective `model7Cost ⬝ᵥ x`. -/
theorem model7Cost_dotProduct (x : Fin 3 → ℝ) :
    model7Cost ⬝ᵥ x = 37.80 * x 0 + 58.62 * x 1 + 96.2 * x 2 := by
  simp [dotProduct, sum_fin3]

/-- Six-row inequality-form constraint matrix (`A *ᵥ x ≥ b`) for the wind–solar–nuclear model:
rows `0, 1, 2` encode early-morning, daytime, and evening demand; rows `3, 4, 5` encode negated
lifecycle emissions, capital budget, and ground-space upper bounds. -/
def model7BaseMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 0.3769 | 0, 1 => 0.01   | 0, _ => 0.29   | 1, 0 => 0.3775 | 1, 1 => 0.9797
    | 1, _ => 0.5    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 2, _ => 0.21   | 3, 0 => -4970
    | 3, 1 => -45000 | 3, _ => -49000 | 4, 0 => -27.45 | 4, 1 => -39.12 | 4, _ => -70.8
    | _, 0 => -1065.6 | _, 1 => -204.5 | _, _ => -3.23

lemma model7BaseMatrix_def :
    model7BaseMatrix = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0.3769 | 0, 1 => 0.01   | 0, _ => 0.29   | 1, 0 => 0.3775 | 1, 1 => 0.9797
      | 1, _ => 0.5    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 2, _ => 0.21   | 3, 0 => -4970
      | 3, 1 => -45000 | 3, _ => -49000 | 4, 0 => -27.45 | 4, 1 => -39.12 | 4, _ => -70.8
      | _, 0 => -1065.6 | _, 1 => -204.5 | _, _ => -3.23 := rfl

@[simp, grind =]
lemma model7BaseMatrix_apply (i : Fin 6) (j : Fin 3) :
    model7BaseMatrix i j = match i.1, j.1 with
      | 0, 0 => 0.3769 | 0, 1 => 0.01   | 0, _ => 0.29   | 1, 0 => 0.3775 | 1, 1 => 0.9797
      | 1, _ => 0.5    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 2, _ => 0.21   | 3, 0 => -4970
      | 3, 1 => -45000 | 3, _ => -49000 | 4, 0 => -27.45 | 4, 1 => -39.12 | 4, _ => -70.8
      | _, 0 => -1065.6 | _, 1 => -204.5 | _, _ => -3.23 := rfl

/-- Parametric right-hand side vector for the six-row wind–solar–nuclear system with ground-space
budget `S` (in ft²), incorporating the `10,279,088` MWh rooftop-solar offset (`204.5 * 10279088`).
-/
def model7ParamRhs (S : ℝ) : Fin 6 → ℝ :=
  fun i ↦ match i.1 with
    | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
    | 3 => -163325000000000 | 4 => -2000000000 | _ => -(S + 204.5 * 10279088)

lemma model7ParamRhs_def (S : ℝ) :
    model7ParamRhs S = fun i : Fin 6 ↦ match i.1 with
      | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
      | 3 => -163325000000000 | 4 => -2000000000 | _ => -(S + 204.5 * 10279088) := rfl

@[simp, grind =]
lemma model7ParamRhs_apply (S : ℝ) (i : Fin 6) :
    model7ParamRhs S i = match i.1 with
      | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
      | 3 => -163325000000000 | 4 => -2000000000 | _ => -(S + 204.5 * 10279088) := rfl

/-- Exact coordinate equivalence between inequality-form primal feasibility for
`(model7BaseMatrix, model7ParamRhs S)` and the six linear resource/demand constraints with
nonnegative generation. -/
theorem isIneqPrimalFeasible_model7Base_iff (S : ℝ) (x : Fin 3 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs S) x ↔
      7069000 ≤ 0.3769 * x 0 + 0.01 * x 1 + 0.29 * x 2 ∧
      13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 + 0.5 * x 2 ∧
      6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 + 0.21 * x 2 ∧
      4970 * x 0 + 45000 * x 1 + 49000 * x 2 ≤ 163325000000000 ∧
      27.45 * x 0 + 39.12 * x 1 + 70.8 * x 2 ≤ 2000000000 ∧
      1065.6 * x 0 + 204.5 * (x 1 - 10279088) + 3.23 * x 2 ≤ S ∧
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  have v3 : (3 : Fin 6).1 = 3 := rfl
  have v4 : (4 : Fin 6).1 = 4 := rfl
  have v5 : (5 : Fin 6).1 = 5 := rfl
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin6, forall_fin3]
  simp only [Matrix.mulVec, dotProduct, sum_fin3, model7BaseMatrix_apply, model7ParamRhs_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, v3, v4, v5]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, hx0, hx1, hx2⟩
    exact ⟨h0, h1, h2, by linarith, by linarith, by linarith, hx0, hx1, hx2⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, hx0, hx1, hx2⟩
    exact ⟨⟨h0, h1, h2, by linarith, by linarith, by linarith⟩, hx0, hx1, hx2⟩

/-- Seven-row constraint matrix for the printed wind–solar–nuclear linear program, adjoining row `6`
(`x 2 ≥ 2,628,000`) for the mandatory single-SMR annual output floor to `model7BaseMatrix`. -/
def model7PrintedMatrix : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < 6 then model7BaseMatrix ⟨i.1, h⟩ j else if j.1 = 2 then 1 else 0

lemma model7PrintedMatrix_def :
    model7PrintedMatrix = Matrix.of fun i j ↦
      if h : i.1 < 6 then model7BaseMatrix ⟨i.1, h⟩ j else if j.1 = 2 then 1 else 0 := rfl

@[simp, grind =]
lemma model7PrintedMatrix_apply (i : Fin 7) (j : Fin 3) :
    model7PrintedMatrix i j =
      if h : i.1 < 6 then model7BaseMatrix ⟨i.1, h⟩ j else if j.1 = 2 then 1 else 0 := rfl

/-- Right-hand side vector for the printed wind–solar–nuclear linear program at default ground-space
cap `S = 50,589,860,000` ft² with mandatory nuclear floor `2,628,000` MWh. -/
def model7PrintedRhs : Fin 7 → ℝ :=
  fun i ↦ if h : i.1 < 6 then model7ParamRhs 50589860000 ⟨i.1, h⟩ else 2628000

lemma model7PrintedRhs_def :
    model7PrintedRhs = fun i : Fin 7 ↦
      if h : i.1 < 6 then model7ParamRhs 50589860000 ⟨i.1, h⟩ else 2628000 := rfl

@[simp, grind =]
lemma model7PrintedRhs_apply (i : Fin 7) :
    model7PrintedRhs i =
      if h : i.1 < 6 then model7ParamRhs 50589860000 ⟨i.1, h⟩ else 2628000 := rfl

private lemma isIneqPrimalFeasible_printed_param_iff (S : ℝ) (x : Fin 3 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model7PrintedMatrix
        (fun i : Fin 7 ↦ if h : i.1 < 6 then model7ParamRhs S ⟨i.1, h⟩ else 2628000) x ↔
      LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs S) x ∧
        2628000 ≤ x 2 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨fun ⟨h, hx⟩ ↦ ⟨⟨fun i ↦ ?_, hx⟩, ?_⟩, fun ⟨⟨h, hx⟩, h6⟩ ↦ ⟨fun i ↦ ?_, hx⟩⟩
  · have hi := h ⟨i.1, by omega⟩
    simpa only [Matrix.mulVec, dotProduct, sum_fin3, model7PrintedMatrix_apply, i.2,
      ↓reduceDIte] using hi
  · have h6 := h 6
    norm_num [Matrix.mulVec, dotProduct, sum_fin3] at h6
    exact h6
  · by_cases hi : i.1 < 6
    · have hb := h ⟨i.1, hi⟩
      simpa only [Matrix.mulVec, dotProduct, sum_fin3, model7PrintedMatrix_apply, hi,
        ↓reduceDIte] using hb
    · have hi6 : i = 6 := by ext; omega
      subst hi6
      norm_num [Matrix.mulVec, dotProduct, sum_fin3]
      exact h6

/-- Primal feasibility for the printed seven-row nuclear model is equivalent to primal feasibility
for `(model7BaseMatrix, model7ParamRhs 50589860000)` together with `2628000 ≤ x 2`. -/
theorem isIneqPrimalFeasible_model7Printed_iff (x : Fin 3 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model7PrintedMatrix model7PrintedRhs x ↔
      LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 50589860000) x ∧
        2628000 ≤ x 2 :=
  isIneqPrimalFeasible_printed_param_iff 50589860000 x

/-! ### Printed mandatory-SMR optimum vs optional and semi-continuous SMR optima -/

/-- Every feasible vector of the printed seven-row nuclear model satisfies `2628000 ≤ x 2` (and in
particular has strictly positive nuclear generation `x 2 ≠ 0`). -/
theorem model7Printed_nuclear_pos {x : Fin 3 → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible model7PrintedMatrix model7PrintedRhs x) :
    2628000 ≤ x 2 ∧ x 2 ≠ 0 := by
  have h2 : 2628000 ≤ x 2 := ((isIneqPrimalFeasible_model7Printed_iff x).mp hx).2
  exact ⟨h2, by linarith⟩

/-- Unique primal optimal generation vector of the printed seven-row nuclear model with mandatory
SMR floor `2628000 ≤ x 2`. -/
noncomputable def model7PrintedOpt : Fin 3 → ℝ :=
  fun j ↦ match j.1 with
    | 0 => 130615534100000 / 5920983 | 1 => 21457662500000 / 5920983 | _ => 2628000

lemma model7PrintedOpt_def :
    model7PrintedOpt = fun j : Fin 3 ↦ match j.1 with
      | 0 => 130615534100000 / 5920983 | 1 => 21457662500000 / 5920983 | _ => 2628000 := rfl

@[simp, grind =] lemma model7PrintedOpt_apply_zero :
    model7PrintedOpt 0 = 130615534100000 / 5920983 := rfl
@[simp, grind =] lemma model7PrintedOpt_apply_one :
    model7PrintedOpt 1 = 21457662500000 / 5920983 := rfl
@[simp, grind =] lemma model7PrintedOpt_apply_two : model7PrintedOpt 2 = 2628000 := rfl

/-- Optimal dual multiplier vector for the printed seven-row nuclear model, supported on daytime
demand (`1`), evening demand (`2`), and the mandatory SMR lower bound (`6`). -/
noncomputable def model7PrintedDualOpt : Fin 7 → ℝ :=
  fun i ↦ match i.1 with
    | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661 | 6 => 1053720707 / 19736610 | _ => 0

lemma model7PrintedDualOpt_def :
    model7PrintedDualOpt = fun i : Fin 7 ↦ match i.1 with
      | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661
      | 6 => 1053720707 / 19736610 | _ => 0 := rfl

@[simp, grind =]
lemma model7PrintedDualOpt_apply (i : Fin 7) :
    model7PrintedDualOpt i = match i.1 with
      | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661
      | 6 => 1053720707 / 19736610 | _ => 0 := rfl

/-- The SMR floor shadow price `model7PrintedDualOpt 6` equals the nuclear reduced-cost excess
`96.2 - 0.5 * y 1 - 0.21 * y 2` and is strictly positive. -/
theorem model7PrintedDualOpt_six_eq_and_pos :
    model7PrintedDualOpt 6 =
      96.2 - 0.5 * model7PrintedDualOpt 1 - 0.21 * model7PrintedDualOpt 2 ∧
      0 < model7PrintedDualOpt 6 := by
  norm_num [model7PrintedDualOpt_apply]

private lemma model7Printed_cert :
    LinearProgramming.IsIneqDualOptimal model7PrintedMatrix model7PrintedRhs model7Cost
      model7PrintedDualOpt ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model7PrintedMatrix model7PrintedRhs model7Cost
        x ↔ x = model7PrintedOpt := by
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_model7Printed_iff, isIneqPrimalFeasible_model7Base_iff]; norm_num
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin7]
    norm_num [Matrix.mulVec, dotProduct, sum_fin7, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin7]
  · intro x _ hcs2
    have r1 := hcs2 1; have r2 := hcs2 2; have r6 := hcs2 6
    norm_num [Matrix.mulVec, dotProduct, sum_fin3] at r1 r2 r6
    funext j; fin_cases j <;> norm_num <;> linarith

/-- Dual optimality of `model7PrintedDualOpt` for the printed seven-row nuclear model. -/
theorem isIneqDualOptimal_model7PrintedDualOpt :
    LinearProgramming.IsIneqDualOptimal model7PrintedMatrix model7PrintedRhs model7Cost
      model7PrintedDualOpt := model7Printed_cert.1

/-- Unique primal optimality characterization for the printed seven-row nuclear model: `x` is primal
optimal if and only if `x = model7PrintedOpt`. -/
theorem isIneqPrimalOptimal_model7Printed_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model7PrintedMatrix model7PrintedRhs model7Cost x ↔
      x = model7PrintedOpt := model7Printed_cert.2 x

/-- Exact objective value `2564006797499600 / 1973661` of `model7PrintedOpt`. -/
theorem model7Cost_dotProduct_model7PrintedOpt :
    model7Cost ⬝ᵥ model7PrintedOpt = 2564006797499600 / 1973661 := by
  norm_num [model7Cost_dotProduct]

/-- Infimal objective value of the printed seven-row nuclear linear program. -/
theorem sInf_model7Printed_eq :
    sInf ((model7Cost ⬝ᵥ ·) '' {x : Fin 3 → ℝ |
      LinearProgramming.IsIneqPrimalFeasible model7PrintedMatrix model7PrintedRhs x}) =
      2564006797499600 / 1973661 :=
  sInf_eq_of_opt (isIneqPrimalOptimal_model7Printed_iff.mpr rfl)
    model7Cost_dotProduct_model7PrintedOpt

/-- Unique primal optimal generation vector `(143803955000000 / 5920983, 24317255000000 / 5920983,
0)` when nuclear power is optional (`0 ≤ x 2`) at default ground-space cap `50,589,860,000` ft². -/
noncomputable def model7RelaxedOpt : Fin 3 → ℝ :=
  fun j ↦ match j.1 with
    | 0 => 143803955000000 / 5920983 | 1 => 24317255000000 / 5920983 | _ => 0

lemma model7RelaxedOpt_def :
    model7RelaxedOpt = fun j : Fin 3 ↦ match j.1 with
      | 0 => 143803955000000 / 5920983 | 1 => 24317255000000 / 5920983 | _ => 0 := rfl

@[simp, grind =] lemma model7RelaxedOpt_apply_zero :
    model7RelaxedOpt 0 = 143803955000000 / 5920983 := rfl
@[simp, grind =] lemma model7RelaxedOpt_apply_one :
    model7RelaxedOpt 1 = 24317255000000 / 5920983 := rfl
@[simp, grind =] lemma model7RelaxedOpt_apply_two : model7RelaxedOpt 2 = 0 := rfl

/-- Optimal dual multiplier vector for the six-row optional-nuclear linear program in the
abundant-space regime, supported on daytime (`1`) and evening (`2`) demand. -/
noncomputable def model7RelaxedDualOpt : Fin 6 → ℝ :=
  fun i ↦ match i.1 with | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661 | _ => 0

lemma model7RelaxedDualOpt_def :
    model7RelaxedDualOpt = fun i : Fin 6 ↦ match i.1 with
      | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661 | _ => 0 := rfl

@[simp, grind =]
lemma model7RelaxedDualOpt_apply (i : Fin 6) :
    model7RelaxedDualOpt i = match i.1 with
      | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661 | _ => 0 := rfl

/-! ### Complete parametric ground-space sensitivity (`0 ≤ S`) -/

/-- Exact ground-space threshold `6383713937304 / 1741` (in ft², `≈ 3.6667 × 10^9`) below which
optimal solar generation is zero and only wind and nuclear are active. -/
noncomputable def model7SolarThreshold : ℝ := 6383713937304 / 1741

lemma model7SolarThreshold_def : model7SolarThreshold = 6383713937304 / 1741 := rfl

/-- Exact ground-space threshold `145764031660933432 / 5920983` (in ft², `≈ 2.4618 × 10^{10}`) at
and above which optimal nuclear generation vanishes and `model7RelaxedOpt` is optimal. -/
noncomputable def model7ZeroNuclearThreshold : ℝ := 145764031660933432 / 5920983

lemma model7ZeroNuclearThreshold_def :
    model7ZeroNuclearThreshold = 145764031660933432 / 5920983 := rfl

/-- Strict ordering `0 < model7SolarThreshold < model7ZeroNuclearThreshold` and exact equality of
`model7ZeroNuclearThreshold` with the ground space occupied by `model7RelaxedOpt`. -/
theorem model7Thresholds_order_and_relaxed_space :
    0 < model7SolarThreshold ∧
      model7SolarThreshold < model7ZeroNuclearThreshold ∧
      1065.6 * model7RelaxedOpt 0 + 204.5 * (model7RelaxedOpt 1 - 10279088) =
        model7ZeroNuclearThreshold := by
  norm_num [model7SolarThreshold_def, model7ZeroNuclearThreshold_def]

/-- Necessary and sufficient ground-space condition for zero-nuclear feasibility: a feasible
wind–solar–nuclear mix with `x 2 = 0` exists if and only if `model7ZeroNuclearThreshold ≤ S`. -/
theorem model7Param_nuclear_zero_feasible_iff {S : ℝ} :
    (∃ x : Fin 3 → ℝ,
      LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs S) x ∧ x 2 = 0) ↔
      model7ZeroNuclearThreshold ≤ S := by
  constructor
  · rintro ⟨x, hx, hx2⟩
    rw [isIneqPrimalFeasible_model7Base_iff] at hx
    rcases hx with ⟨_, h1, h2, _, _, h5, _, _, _⟩
    rw [model7ZeroNuclearThreshold_def]
    norm_num at h1 h2 h5 ⊢
    linarith
  · intro hS
    refine ⟨model7RelaxedOpt, ?_, rfl⟩
    rw [isIneqPrimalFeasible_model7Base_iff]; rw [model7ZeroNuclearThreshold_def] at hS
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
      by norm_num, by norm_num, by norm_num⟩
    norm_num; linarith

/-- Closed-form three-regime piecewise-linear optimal generation trajectory `model7ParamOpt S` for
any ground-space cap `S ≥ 0`. -/
noncomputable def model7ParamOpt (S : ℝ) : Fin 3 → ℝ :=
  if S ≤ model7SolarThreshold then
    fun j ↦ match j.1 with
      | 0 => (26250 * S + 52754506770000) / 27872839 | 1 => 0
      | _ => (735465543672800 - 30700 * S) / 27872839
  else if S ≤ model7ZeroNuclearThreshold then
    fun j ↦ match j.1 with
      | 0 => (1127418790951380000 + 501842500 * S) / 555103046741
      | 1 => (108812500 * S - 398982121081500000) / 555103046741
      | _ => (14576403166093343200 - 592098300 * S) / 555103046741
  else model7RelaxedOpt

lemma model7ParamOpt_def (S : ℝ) :
    model7ParamOpt S =
      if S ≤ model7SolarThreshold then
        fun j : Fin 3 ↦ match j.1 with
          | 0 => (26250 * S + 52754506770000) / 27872839 | 1 => 0
          | _ => (735465543672800 - 30700 * S) / 27872839
      else if S ≤ model7ZeroNuclearThreshold then
        fun j : Fin 3 ↦ match j.1 with
          | 0 => (1127418790951380000 + 501842500 * S) / 555103046741
          | 1 => (108812500 * S - 398982121081500000) / 555103046741
          | _ => (14576403166093343200 - 592098300 * S) / 555103046741
      else model7RelaxedOpt := rfl

@[simp, grind =]
lemma model7ParamOpt_apply_zero (S : ℝ) :
    model7ParamOpt S 0 =
      if S ≤ model7SolarThreshold then (26250 * S + 52754506770000) / 27872839
      else if S ≤ model7ZeroNuclearThreshold then
        (1127418790951380000 + 501842500 * S) / 555103046741
      else 143803955000000 / 5920983 := by
  simp only [model7ParamOpt_def]; split_ifs <;> rfl

@[simp, grind =]
lemma model7ParamOpt_apply_one (S : ℝ) :
    model7ParamOpt S 1 =
      if S ≤ model7SolarThreshold then 0
      else if S ≤ model7ZeroNuclearThreshold then
        (108812500 * S - 398982121081500000) / 555103046741
      else 24317255000000 / 5920983 := by
  simp only [model7ParamOpt_def]; split_ifs <;> rfl

@[simp, grind =]
lemma model7ParamOpt_apply_two (S : ℝ) :
    model7ParamOpt S 2 =
      if S ≤ model7SolarThreshold then (735465543672800 - 30700 * S) / 27872839
      else if S ≤ model7ZeroNuclearThreshold then
        (14576403166093343200 - 592098300 * S) / 555103046741
      else 0 := by
  simp only [model7ParamOpt_def]; split_ifs <;> rfl

/-- Piecewise-constant optimal dual multiplier trajectory `model7ParamDualOpt S` certifying
optimality of `model7ParamOpt S` across all three space regimes `S ≥ 0`. -/
noncomputable def model7ParamDualOpt (S : ℝ) : Fin 6 → ℝ :=
  if S ≤ model7SolarThreshold then
    fun i ↦ match i.1 with | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0
  else if S ≤ model7ZeroNuclearThreshold then
    fun i ↦ match i.1 with
      | 1 => 38139258893600 / 555103046741 | 2 => 163968519934250 / 555103046741
      | 5 => 31611621210 / 555103046741 | _ => 0
  else model7RelaxedDualOpt

lemma model7ParamDualOpt_def (S : ℝ) :
    model7ParamDualOpt S =
      if S ≤ model7SolarThreshold then
        fun i : Fin 6 ↦ match i.1 with
          | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0
      else if S ≤ model7ZeroNuclearThreshold then
        fun i : Fin 6 ↦ match i.1 with
          | 1 => 38139258893600 / 555103046741 | 2 => 163968519934250 / 555103046741
          | 5 => 31611621210 / 555103046741 | _ => 0
      else model7RelaxedDualOpt := rfl

@[simp, grind =]
lemma model7ParamDualOpt_apply (S : ℝ) (i : Fin 6) :
    model7ParamDualOpt S i =
      if S ≤ model7SolarThreshold then
        match i.1 with | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0
      else if S ≤ model7ZeroNuclearThreshold then
        match i.1 with
          | 1 => 38139258893600 / 555103046741 | 2 => 163968519934250 / 555103046741
          | 5 => 31611621210 / 555103046741 | _ => 0
      else model7RelaxedDualOpt i := by
  simp only [model7ParamDualOpt_def]; split_ifs <;> rfl

private lemma model7Param_cert_regime1 {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ model7SolarThreshold) :
    LinearProgramming.IsIneqDualOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
      (model7ParamDualOpt S) ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
        x ↔ x = model7ParamOpt S := by
  have hx_eq : model7ParamOpt S = fun j : Fin 3 ↦ match j.1 with
      | 0 => (26250 * S + 52754506770000) / 27872839 | 1 => 0
      | _ => (735465543672800 - 30700 * S) / 27872839 := by
    simp only [model7ParamOpt_def, h1, ↓reduceIte]
  have hy_eq : model7ParamDualOpt S = fun i : Fin 6 ↦ match i.1 with
      | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0 := by
    simp only [model7ParamDualOpt_def, h1, ↓reduceIte]
  rw [hx_eq, hy_eq]; rw [model7SolarThreshold_def] at h1
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_model7Base_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩ <;> (norm_num; ring_nf; linarith)
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, sum_fin6, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin6]; ring
  · intro x hcs1 hcs2
    have c1 := hcs1 1; have r2 := hcs2 2; have r5 := hcs2 5
    norm_num [Matrix.mulVec, dotProduct, sum_fin3, sum_fin6, Matrix.transpose_apply] at c1 r2 r5
    funext j; fin_cases j
    · norm_num; ring_nf at r2 r5 ⊢; linarith
    · simpa using c1
    · norm_num; ring_nf at r2 r5 ⊢; linarith

private lemma model7Param_cert_regime2 {S : ℝ}
    (h1 : ¬ S ≤ model7SolarThreshold) (h2 : S ≤ model7ZeroNuclearThreshold) :
    LinearProgramming.IsIneqDualOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
      (model7ParamDualOpt S) ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
        x ↔ x = model7ParamOpt S := by
  have hx_eq : model7ParamOpt S = fun j : Fin 3 ↦ match j.1 with
      | 0 => (1127418790951380000 + 501842500 * S) / 555103046741
      | 1 => (108812500 * S - 398982121081500000) / 555103046741
      | _ => (14576403166093343200 - 592098300 * S) / 555103046741 := by
    simp only [model7ParamOpt_def, h1, h2, ↓reduceIte]
  have hy_eq : model7ParamDualOpt S = fun i : Fin 6 ↦ match i.1 with
      | 1 => 38139258893600 / 555103046741 | 2 => 163968519934250 / 555103046741
      | 5 => 31611621210 / 555103046741 | _ => 0 := by
    simp only [model7ParamDualOpt_def, h1, h2, ↓reduceIte]
  rw [hx_eq, hy_eq]
  rw [model7SolarThreshold_def] at h1; rw [model7ZeroNuclearThreshold_def] at h2
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_model7Base_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; ring_nf; linarith)
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, sum_fin6, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin6]; ring
  · intro x _ hcs2
    have r1 := hcs2 1; have r2 := hcs2 2; have r5 := hcs2 5
    norm_num [Matrix.mulVec, dotProduct, sum_fin3] at r1 r2 r5
    funext j; fin_cases j <;> (norm_num; ring_nf at r1 r2 r5 ⊢; linarith)

private lemma model7Param_cert_regime3 {S : ℝ} (h2 : ¬ S ≤ model7ZeroNuclearThreshold) :
    LinearProgramming.IsIneqDualOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
      (model7ParamDualOpt S) ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
        x ↔ x = model7ParamOpt S := by
  have h1 : ¬ S ≤ model7SolarThreshold := by
    rw [model7SolarThreshold_def]; rw [model7ZeroNuclearThreshold_def] at h2; linarith
  have hx_eq : model7ParamOpt S = model7RelaxedOpt := by
    simp only [model7ParamOpt_def, h1, h2, ↓reduceIte]
  have hy_eq : model7ParamDualOpt S = model7RelaxedDualOpt := by
    simp only [model7ParamDualOpt_def, h1, h2, ↓reduceIte]
  rw [hx_eq, hy_eq]; rw [model7ZeroNuclearThreshold_def] at h2
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_model7Base_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
      by norm_num, by norm_num, by norm_num⟩
    norm_num; linarith
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, sum_fin6, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin6]
  · intro x hcs1 hcs2
    have c2 := hcs1 2; have r1 := hcs2 1; have r2 := hcs2 2
    norm_num [Matrix.mulVec, dotProduct, sum_fin3, sum_fin6, Matrix.transpose_apply] at c2 r1 r2
    funext j; fin_cases j <;> norm_num <;> linarith

/-- Dual optimality of `model7ParamDualOpt S` for every ground-space cap `0 ≤ S`. -/
theorem isIneqDualOptimal_model7ParamDualOpt {S : ℝ} (hS : 0 ≤ S) :
    LinearProgramming.IsIneqDualOptimal model7BaseMatrix (model7ParamRhs S) model7Cost
      (model7ParamDualOpt S) := by
  by_cases h1 : S ≤ model7SolarThreshold
  · exact (model7Param_cert_regime1 hS h1).1
  · by_cases h2 : S ≤ model7ZeroNuclearThreshold
    · exact (model7Param_cert_regime2 h1 h2).1
    · exact (model7Param_cert_regime3 h2).1

/-- Complete parametric primal optimality theorem: for every `0 ≤ S`, `model7ParamOpt S` is the
unique primal optimal solution of `(model7BaseMatrix, model7ParamRhs S, model7Cost)`. -/
theorem isIneqPrimalOptimal_model7Param_iff {S : ℝ} (hS : 0 ≤ S) {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs S) model7Cost x ↔
      x = model7ParamOpt S := by
  by_cases h1 : S ≤ model7SolarThreshold
  · exact (model7Param_cert_regime1 hS h1).2 x
  · by_cases h2 : S ≤ model7ZeroNuclearThreshold
    · exact (model7Param_cert_regime2 h1 h2).2 x
    · exact (model7Param_cert_regime3 h2).2 x

/-- Optimal wind generation `model7ParamOpt S 0` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_model7ParamOpt_wind :
    MonotoneOn (fun S ↦ model7ParamOpt S 0) (Set.Ici 0) := by
  intro S₁ _ S₂ _ hle
  simp only [model7ParamOpt_apply_zero]
  exact monotone_piecewise3 (a := model7SolarThreshold) (b := model7ZeroNuclearThreshold)
    (c₃ := 143803955000000 / 5920983)
    (f₁ := fun S ↦ (26250 * S + 52754506770000) / 27872839)
    (f₂ := fun S ↦ (1127418790951380000 + 501842500 * S) / 555103046741)
    (by norm_num [model7SolarThreshold_def, model7ZeroNuclearThreshold_def])
    (by norm_num [model7SolarThreshold_def]) (by norm_num [model7ZeroNuclearThreshold_def])
    (fun _ _ h ↦ by ring_nf; linarith) (fun _ _ h ↦ by ring_nf; linarith) hle

/-- Optimal wind generation `model7ParamOpt S 0` is strictly increasing on
`[0, model7ZeroNuclearThreshold]`. -/
theorem strictMonoOn_model7ParamOpt_wind :
    StrictMonoOn (fun S ↦ model7ParamOpt S 0) (Set.Icc 0 model7ZeroNuclearThreshold) := by
  rintro S₁ ⟨_, h₁⟩ S₂ ⟨_, h₂⟩ hlt
  rw [model7ZeroNuclearThreshold_def] at h₁ h₂
  simp only [model7ParamOpt_apply_zero, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]
  by_cases c1 : S₁ ≤ 6383713937304 / 1741 <;> by_cases c2 : S₂ ≤ 6383713937304 / 1741 <;>
    simp only [c1, c2, h₁, h₂, ↓reduceIte] <;> (ring_nf; linarith)

/-- Optimal solar generation `model7ParamOpt S 1` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_model7ParamOpt_solar :
    MonotoneOn (fun S ↦ model7ParamOpt S 1) (Set.Ici 0) := by
  intro S₁ _ S₂ _ hle
  simp only [model7ParamOpt_apply_one]
  exact monotone_piecewise3 (a := model7SolarThreshold) (b := model7ZeroNuclearThreshold)
    (c₃ := 24317255000000 / 5920983) (f₁ := fun _ ↦ 0)
    (f₂ := fun S ↦ (108812500 * S - 398982121081500000) / 555103046741)
    (by norm_num [model7SolarThreshold_def, model7ZeroNuclearThreshold_def])
    (by norm_num [model7SolarThreshold_def]) (by norm_num [model7ZeroNuclearThreshold_def])
    (fun _ _ _ ↦ le_rfl) (fun _ _ h ↦ by ring_nf; linarith) hle

/-- Optimal solar generation `model7ParamOpt S 1` is strictly increasing on
`[model7SolarThreshold, model7ZeroNuclearThreshold]`. -/
theorem strictMonoOn_model7ParamOpt_solar :
    StrictMonoOn (fun S ↦ model7ParamOpt S 1)
      (Set.Icc model7SolarThreshold model7ZeroNuclearThreshold) := by
  rintro S₁ ⟨h₁a, h₁b⟩ S₂ ⟨_, h₂b⟩ hlt
  rw [model7SolarThreshold_def] at h₁a; rw [model7ZeroNuclearThreshold_def] at h₁b h₂b
  have h₂a : ¬ S₂ ≤ 6383713937304 / 1741 := by linarith
  simp only [model7ParamOpt_apply_one, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]
  by_cases c1 : S₁ ≤ 6383713937304 / 1741 <;> simp only [c1, h₂a, h₁b, h₂b, ↓reduceIte] <;>
    (ring_nf; linarith)

/-- Optimal nuclear generation `model7ParamOpt S 2` is strictly decreasing on
`[0, model7ZeroNuclearThreshold]`. -/
theorem strictAntiOn_model7ParamOpt_nuclear :
    StrictAntiOn (fun S ↦ model7ParamOpt S 2) (Set.Icc 0 model7ZeroNuclearThreshold) := by
  rintro S₁ ⟨_, h₁⟩ S₂ ⟨_, h₂⟩ hlt
  rw [model7ZeroNuclearThreshold_def] at h₁ h₂
  simp only [model7ParamOpt_apply_two, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]
  by_cases c1 : S₁ ≤ 6383713937304 / 1741 <;> by_cases c2 : S₂ ≤ 6383713937304 / 1741 <;>
    simp only [c1, c2, h₁, h₂, ↓reduceIte] <;> (ring_nf; linarith)

/-- Optimal nuclear generation `model7ParamOpt S 2` is antitone (nonincreasing) on `[0, ∞)`. -/
theorem antitoneOn_model7ParamOpt_nuclear :
    AntitoneOn (fun S ↦ model7ParamOpt S 2) (Set.Ici 0) := by
  intro S₁ _ S₂ _ hle
  have hmono := monotone_piecewise3 (a := model7SolarThreshold) (b := model7ZeroNuclearThreshold)
    (c₃ := 0) (f₁ := fun S ↦ -(735465543672800 - 30700 * S) / 27872839)
    (f₂ := fun S ↦ -(14576403166093343200 - 592098300 * S) / 555103046741)
    (by norm_num [model7SolarThreshold_def, model7ZeroNuclearThreshold_def])
    (by norm_num [model7SolarThreshold_def]) (by norm_num [model7ZeroNuclearThreshold_def])
    (fun _ _ h ↦ by ring_nf; linarith) (fun _ _ h ↦ by ring_nf; linarith) hle
  simp only [model7ParamOpt_apply_two]
  by_cases h1 : S₁ ≤ model7SolarThreshold <;> by_cases h2 : S₁ ≤ model7ZeroNuclearThreshold <;>
    by_cases h3 : S₂ ≤ model7SolarThreshold <;> by_cases h4 : S₂ ≤ model7ZeroNuclearThreshold <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] at hmono ⊢ <;> (ring_nf at hmono ⊢; linarith)

/-- Optimal nuclear generation `model7ParamOpt S 2` vanishes if and only if
`model7ZeroNuclearThreshold ≤ S`. -/
theorem model7ParamOpt_nuclear_eq_zero_iff {S : ℝ} :
    model7ParamOpt S 2 = 0 ↔ model7ZeroNuclearThreshold ≤ S := by
  simp only [model7ParamOpt_apply_two, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]
  by_cases h1 : S ≤ 6383713937304 / 1741
  · simp only [h1, ↓reduceIte]; constructor <;> intro h <;> (ring_nf at h ⊢; linarith)
  · by_cases h2 : S ≤ 145764031660933432 / 5920983
    · simp only [h1, h2, ↓reduceIte]; constructor <;> intro h <;> (ring_nf at h ⊢; linarith)
    · simp only [h1, h2, ↓reduceIte, true_iff]; linarith

/-- Optimal solar generation `model7ParamOpt S 1` vanishes if and only if
`S ≤ model7SolarThreshold`. -/
theorem model7ParamOpt_solar_eq_zero_iff {S : ℝ} :
    model7ParamOpt S 1 = 0 ↔ S ≤ model7SolarThreshold := by
  simp only [model7ParamOpt_apply_one, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]
  by_cases h1 : S ≤ 6383713937304 / 1741
  · simp [h1]
  · by_cases h2 : S ≤ 145764031660933432 / 5920983
    · simp only [h1, h2, ↓reduceIte, iff_false]
      intro h
      have h0 : 108812500 * S - 398982121081500000 = 0 :=
        (div_eq_zero_iff.mp h).resolve_right (by norm_num)
      linarith
    · norm_num [h1, h2]

/-! ### Optional and semi-continuous SMR optimality at `S = 50,589,860,000` -/

/-- Dual optimality of `model7RelaxedDualOpt` at default ground-space cap `50,589,860,000` ft². -/
theorem isIneqDualOptimal_model7RelaxedDualOpt :
    LinearProgramming.IsIneqDualOptimal model7BaseMatrix (model7ParamRhs 50589860000) model7Cost
      model7RelaxedDualOpt := by
  have hS : (0 : ℝ) ≤ 50589860000 := by norm_num
  have hEq : model7ParamDualOpt 50589860000 = model7RelaxedDualOpt := by
    rw [model7ParamDualOpt_def, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]; norm_num
  exact hEq ▸ isIneqDualOptimal_model7ParamDualOpt hS

/-- Unique primal optimality characterization for the optional-nuclear model (`0 ≤ x 2`) at default
ground-space cap `50,589,860,000` ft²: `x` is primal optimal iff `x = model7RelaxedOpt` (with zero
nuclear generation). -/
theorem isIneqPrimalOptimal_model7Relaxed_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs 50589860000) model7Cost
      x ↔ x = model7RelaxedOpt := by
  have hS : (0 : ℝ) ≤ 50589860000 := by norm_num
  have hEq : model7ParamOpt 50589860000 = model7RelaxedOpt := by
    rw [model7ParamOpt_def, model7SolarThreshold_def, model7ZeroNuclearThreshold_def]; norm_num
  rw [isIneqPrimalOptimal_model7Param_iff hS, hEq]

/-- Exact objective value `2287088995700000 / 1973661` of `model7RelaxedOpt`, strictly below the
mandatory-SMR optimal value `2564006797499600 / 1973661`. -/
theorem model7Cost_dotProduct_model7RelaxedOpt :
    model7Cost ⬝ᵥ model7RelaxedOpt = 2287088995700000 / 1973661 ∧
      model7Cost ⬝ᵥ model7RelaxedOpt < model7Cost ⬝ᵥ model7PrintedOpt := by
  norm_num [model7Cost_dotProduct]

/-- Infimal objective value of the optional-nuclear linear program at `S = 50,589,860,000` ft². -/
theorem sInf_model7Relaxed_eq :
    sInf ((model7Cost ⬝ᵥ ·) '' {x : Fin 3 → ℝ |
      LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 50589860000) x}) =
      2287088995700000 / 1973661 :=
  sInf_eq_of_opt (isIneqPrimalOptimal_model7Relaxed_iff.mpr rfl)
    model7Cost_dotProduct_model7RelaxedOpt.1

/-- Under the semi-continuous disjunctive SMR reactor constraint (`x 2 = 0 ∨ 2628000 ≤ x 2`) at
default space `50,589,860,000` ft², `model7RelaxedOpt` is the unique global minimizer of
`model7Cost ⬝ᵥ x`. -/
theorem model7Disjunctive_optimal_iff {x : Fin 3 → ℝ} :
    ((LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 50589860000) x ∧
        (x 2 = 0 ∨ 2628000 ≤ x 2)) ∧
      ∀ x', LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 50589860000)
          x' → (x' 2 = 0 ∨ 2628000 ≤ x' 2) → model7Cost ⬝ᵥ x ≤ model7Cost ⬝ᵥ x') ↔
      x = model7RelaxedOpt := by
  have hrel_opt : LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix
      (model7ParamRhs 50589860000) model7Cost model7RelaxedOpt :=
    isIneqPrimalOptimal_model7Relaxed_iff.mpr rfl
  constructor
  · rintro ⟨⟨hx_feas, _⟩, hx_min⟩
    have hle : model7Cost ⬝ᵥ x ≤ model7Cost ⬝ᵥ model7RelaxedOpt :=
      hx_min model7RelaxedOpt hrel_opt.isIneqPrimalFeasible (Or.inl rfl)
    exact isIneqPrimalOptimal_model7Relaxed_iff.mp
      ⟨hx_feas, fun x' hx' ↦ hle.trans (hrel_opt.le_dotProduct hx')⟩
  · rintro rfl
    exact ⟨⟨hrel_opt.isIneqPrimalFeasible, Or.inl rfl⟩,
      fun x' hx' _ ↦ hrel_opt.le_dotProduct hx'⟩

/-! ### Reduced-space nuclear linear program (`S = 205,898,600`) and direct-footprint analysis -/

/-- Under the reduced ground-space cap `S = 205,898,600` ft², no vector with zero nuclear generation
is primal feasible. -/
theorem model7Reduced_infeasible_of_nuclear_zero {x : Fin 3 → ℝ} (hx0 : x 2 = 0) :
    ¬ LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 205898600) x := by
  intro hx
  have hS := model7Param_nuclear_zero_feasible_iff.mp ⟨x, hx, hx0⟩
  rw [model7ZeroNuclearThreshold_def] at hS; norm_num at hS

/-- Candidate annual generation vector `(25821247, 2190438, 2628000)` (in MWh of wind, rooftop
solar, and nuclear energy) evaluated under the `7.46 ft^2/MWh` direct wind-pad footprint. -/
def table9Vec : Fin 3 → ℝ := fun j ↦ match j.1 with | 0 => 25821247 | 1 => 2190438 | _ => 2628000

lemma table9Vec_def :
    table9Vec = fun j : Fin 3 ↦ match j.1 with | 0 => 25821247 | 1 => 2190438 | _ => 2628000 := rfl

@[simp, grind =] lemma table9Vec_apply_zero : table9Vec 0 = 25821247 := rfl
@[simp, grind =] lemma table9Vec_apply_one : table9Vec 1 = 2190438 := rfl
@[simp, grind =] lemma table9Vec_apply_two : table9Vec 2 = 2628000 := rfl

/-- The vector `table9Vec` violates the `1065.6 ft^2/MWh` total wind-farm project-area constraint at
`S = 205,898,600` ft² and is therefore infeasible for `(model7BaseMatrix, model7ParamRhs
205898600)`. -/
theorem table9Vec_not_feasible_model7Reduced :
    ¬ LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 205898600)
      table9Vec := by
  rw [isIneqPrimalFeasible_model7Base_iff]; norm_num

/-- Under the `7.46 ft^2/MWh` direct wind turbine pad footprint (with rooftop solar `x 1 ≤ 2190438`
occupying zero ground area), `table9Vec` satisfies `7.46 * x 0 + 3.23 * x 2 ≤ 205898600` as well as
all three time-of-day demand bounds, emissions, budget, and SMR lower bounds, with strict morning
and evening overproduction. -/
theorem table9Vec_direct_footprint_bounds :
    7.46 * table9Vec 0 + 3.23 * table9Vec 2 = 201114942.62 ∧
      7.46 * table9Vec 0 + 3.23 * table9Vec 2 ≤ 205898600 ∧
      table9Vec 1 ≤ 2190438 ∧
      7069000 < (model7BaseMatrix *ᵥ table9Vec) 0 ∧
      13192000 ≤ (model7BaseMatrix *ᵥ table9Vec) 1 ∧
      6006000 < (model7BaseMatrix *ᵥ table9Vec) 2 := by
  norm_num [Matrix.mulVec, dotProduct, sum_fin3]

/-- Unique primal optimal generation vector `(58159345020000 / 27872839, 0,
729144456652800 / 27872839)` for the reduced-space nuclear linear program (`S = 205,898,600` ft²).
-/
noncomputable def model7ReducedOpt : Fin 3 → ℝ :=
  fun j ↦ match j.1 with
    | 0 => 58159345020000 / 27872839 | 1 => 0 | _ => 729144456652800 / 27872839

lemma model7ReducedOpt_def :
    model7ReducedOpt = fun j : Fin 3 ↦ match j.1 with
      | 0 => 58159345020000 / 27872839 | 1 => 0 | _ => 729144456652800 / 27872839 := rfl

@[simp, grind =] lemma model7ReducedOpt_apply_zero :
    model7ReducedOpt 0 = 58159345020000 / 27872839 := rfl
@[simp, grind =] lemma model7ReducedOpt_apply_one : model7ReducedOpt 1 = 0 := rfl
@[simp, grind =] lemma model7ReducedOpt_apply_two :
    model7ReducedOpt 2 = 729144456652800 / 27872839 := rfl

/-- Optimal dual multiplier vector for the reduced-space nuclear linear program (`S = 205,898,600`
ft²), supported on evening demand (`2`) and the ground-space constraint (`5`). -/
noncomputable def model7ReducedDualOpt : Fin 6 → ℝ :=
  fun i ↦ match i.1 with | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0

lemma model7ReducedDualOpt_def :
    model7ReducedDualOpt = fun i : Fin 6 ↦ match i.1 with
      | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0 := rfl

@[simp, grind =]
lemma model7ReducedDualOpt_apply (i : Fin 6) :
    model7ReducedDualOpt i = match i.1 with
      | 2 => 12798578250 / 27872839 | 5 => 1961090 / 27872839 | _ => 0 := rfl

/-- Seven-row right-hand side vector for the reduced-space nuclear model (`S = 205,898,600` ft²)
including the mandatory SMR lower bound `2,628,000 ≤ x 2`. -/
def model7ReducedPrintedRhs : Fin 7 → ℝ :=
  fun i ↦ if h : i.1 < 6 then model7ParamRhs 205898600 ⟨i.1, h⟩ else 2628000

lemma model7ReducedPrintedRhs_def :
    model7ReducedPrintedRhs = fun i : Fin 7 ↦
      if h : i.1 < 6 then model7ParamRhs 205898600 ⟨i.1, h⟩ else 2628000 := rfl

@[simp, grind =]
lemma model7ReducedPrintedRhs_apply (i : Fin 7) :
    model7ReducedPrintedRhs i =
      if h : i.1 < 6 then model7ParamRhs 205898600 ⟨i.1, h⟩ else 2628000 := rfl

/-- Evaluation of `model7ParamOpt` at `S = 205,898,600` equals `model7ReducedOpt`. -/
theorem model7ParamOpt_reduced_eq : model7ParamOpt 205898600 = model7ReducedOpt := by
  funext j; fin_cases j <;> norm_num [model7SolarThreshold_def]

/-- Dual optimality of `model7ReducedDualOpt` for the reduced-space nuclear model (`S = 205,898,600`
ft²). -/
theorem isIneqDualOptimal_model7ReducedDualOpt :
    LinearProgramming.IsIneqDualOptimal model7BaseMatrix (model7ParamRhs 205898600) model7Cost
      model7ReducedDualOpt := by
  have hS : (0 : ℝ) ≤ 205898600 := by norm_num
  have hEq : model7ParamDualOpt 205898600 = model7ReducedDualOpt := by
    rw [model7ParamDualOpt_def, model7SolarThreshold_def]; norm_num; rfl
  exact hEq ▸ isIneqDualOptimal_model7ParamDualOpt hS

/-- Unique primal optimality characterization for the reduced-space nuclear model (`S = 205,898,600`
ft², `0 ≤ x 2`). -/
theorem isIneqPrimalOptimal_model7Reduced_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix (model7ParamRhs 205898600) model7Cost
      x ↔ x = model7ReducedOpt := by
  have hS : (0 : ℝ) ≤ 205898600 := by norm_num
  rw [isIneqPrimalOptimal_model7Param_iff hS, model7ParamOpt_reduced_eq]

/-- Adding the mandatory SMR lower bound `2,628,000 ≤ x 2` at reduced space `S = 205,898,600` ft²
leaves the unique primal optimal solution unchanged (`x = model7ReducedOpt`). -/
theorem isIneqPrimalOptimal_model7ReducedPrinted_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model7PrintedMatrix model7ReducedPrintedRhs model7Cost
      x ↔ x = model7ReducedOpt := by
  have hfeas := isIneqPrimalFeasible_printed_param_iff 205898600
  have hred_opt : LinearProgramming.IsIneqPrimalOptimal model7BaseMatrix
      (model7ParamRhs 205898600) model7Cost model7ReducedOpt :=
    isIneqPrimalOptimal_model7Reduced_iff.mpr rfl
  have hred_smr : (2628000 : ℝ) ≤ model7ReducedOpt 2 := by norm_num
  constructor
  · intro hx
    have hx_base := ((hfeas x).mp hx.isIneqPrimalFeasible).1
    have hle := hx.le_dotProduct
      ((hfeas model7ReducedOpt).mpr ⟨hred_opt.isIneqPrimalFeasible, hred_smr⟩)
    exact isIneqPrimalOptimal_model7Reduced_iff.mp
      ⟨hx_base, fun x' hx' ↦ hle.trans (hred_opt.le_dotProduct hx')⟩
  · rintro rfl
    exact ⟨(hfeas model7ReducedOpt).mpr ⟨hred_opt.isIneqPrimalFeasible, hred_smr⟩,
      fun x' hx' ↦ hred_opt.le_dotProduct ((hfeas x').mp hx').1⟩

/-- Exact optimal objective value `72342119971755360 / 27872839` and `sInf` characterization for the
reduced-space nuclear linear program (`S = 205,898,600` ft²). -/
theorem sInf_model7Reduced_eq :
    model7Cost ⬝ᵥ model7ReducedOpt = 72342119971755360 / 27872839 ∧
      sInf ((model7Cost ⬝ᵥ ·) '' {x : Fin 3 → ℝ |
        LinearProgramming.IsIneqPrimalFeasible model7BaseMatrix (model7ParamRhs 205898600) x}) =
        72342119971755360 / 27872839 := by
  have hv : model7Cost ⬝ᵥ model7ReducedOpt = 72342119971755360 / 27872839 := by
    norm_num [model7Cost_dotProduct]
  exact ⟨hv, sInf_eq_of_opt (isIneqPrimalOptimal_model7Reduced_iff.mpr rfl) hv⟩

/-- At `model7ReducedOpt`, nuclear generation exceeds the SMR floor `2,628,000`, evening demand and
the `205,898,600` ft² ground-space bound hold with equality, and both early-morning and daytime
production strictly exceed demand. -/
theorem model7ReducedOpt_overproduction :
    2628000 < model7ReducedOpt 2 ∧
      7069000 < (model7BaseMatrix *ᵥ model7ReducedOpt) 0 ∧
      13192000 < (model7BaseMatrix *ᵥ model7ReducedOpt) 1 ∧
      (model7BaseMatrix *ᵥ model7ReducedOpt) 2 = 6006000 ∧
      1065.6 * model7ReducedOpt 0 + 204.5 * (model7ReducedOpt 1 - 10279088) +
        3.23 * model7ReducedOpt 2 = 205898600 := by
  norm_num [Matrix.mulVec, dotProduct, sum_fin3]

/-! ### Geothermal three-source linear programs: printed, levelized-cost, and prose variants -/

/-- Six-row inequality-form constraint matrix (`A *ᵥ x ≥ b`) for the wind (`0`), solar (`1`), and
geothermal (`2`) three-source model. -/
def model8Matrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 0.3769 | 0, 1 => 0.01   | 0, _ => 0.2916 | 1, 0 => 0.3775 | 1, 1 => 0.9797
    | 1, _ => 0.5    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 2, _ => 0.21   | 3, 0 => -4970
    | 3, 1 => -45000 | 3, _ => -38000 | 4, 0 => -27.45 | 4, 1 => -39.12 | 4, _ => -21.8
    | _, 0 => -1065.6 | _, 1 => -204.5 | _, _ => -9.6875

lemma model8Matrix_def :
    model8Matrix = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0.3769 | 0, 1 => 0.01   | 0, _ => 0.2916 | 1, 0 => 0.3775 | 1, 1 => 0.9797
      | 1, _ => 0.5    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 2, _ => 0.21   | 3, 0 => -4970
      | 3, 1 => -45000 | 3, _ => -38000 | 4, 0 => -27.45 | 4, 1 => -39.12 | 4, _ => -21.8
      | _, 0 => -1065.6 | _, 1 => -204.5 | _, _ => -9.6875 := rfl

@[simp, grind =]
lemma model8Matrix_apply (i : Fin 6) (j : Fin 3) :
    model8Matrix i j = match i.1, j.1 with
      | 0, 0 => 0.3769 | 0, 1 => 0.01   | 0, _ => 0.2916 | 1, 0 => 0.3775 | 1, 1 => 0.9797
      | 1, _ => 0.5    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 2, _ => 0.21   | 3, 0 => -4970
      | 3, 1 => -45000 | 3, _ => -38000 | 4, 0 => -27.45 | 4, 1 => -39.12 | 4, _ => -21.8
      | _, 0 => -1065.6 | _, 1 => -204.5 | _, _ => -9.6875 := rfl

/-- Right-hand side vector for the six-row wind–solar–geothermal linear program with emissions cap
`3.578 × 10^{12}` g CO₂, capital budget `2 × 10^9` USD, and ground space `50,589,860,000` ft². -/
def model8Rhs : Fin 6 → ℝ :=
  fun i ↦ match i.1 with
    | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
    | 3 => -3578000000000 | 4 => -2000000000 | _ => -(50589860000 + 204.5 * 10279088)

lemma model8Rhs_def :
    model8Rhs = fun i : Fin 6 ↦ match i.1 with
      | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
      | 3 => -3578000000000 | 4 => -2000000000 | _ => -(50589860000 + 204.5 * 10279088) := rfl

@[simp, grind =]
lemma model8Rhs_apply (i : Fin 6) :
    model8Rhs i = match i.1 with
      | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
      | 3 => -3578000000000 | 4 => -2000000000 | _ => -(50589860000 + 204.5 * 10279088) := rfl

/-- Exact coordinate equivalence between inequality-form primal feasibility for
`(model8Matrix, model8Rhs)` and the six linear wind–solar–geothermal constraints with nonnegative
generation. -/
theorem isIneqPrimalFeasible_model8_iff (x : Fin 3 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model8Matrix model8Rhs x ↔
      7069000 ≤ 0.3769 * x 0 + 0.01 * x 1 + 0.2916 * x 2 ∧
      13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 + 0.5 * x 2 ∧
      6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 + 0.21 * x 2 ∧
      4970 * x 0 + 45000 * x 1 + 38000 * x 2 ≤ 3578000000000 ∧
      27.45 * x 0 + 39.12 * x 1 + 21.8 * x 2 ≤ 2000000000 ∧
      1065.6 * x 0 + 204.5 * (x 1 - 10279088) + 9.6875 * x 2 ≤ 50589860000 ∧
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  have v3 : (3 : Fin 6).1 = 3 := rfl
  have v4 : (4 : Fin 6).1 = 4 := rfl
  have v5 : (5 : Fin 6).1 = 5 := rfl
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin6, forall_fin3]
  simp only [Matrix.mulVec, dotProduct, sum_fin3, model8Matrix_apply, model8Rhs_apply, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, v3, v4, v5]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, hx0, hx1, hx2⟩
    exact ⟨h0, h1, h2, by linarith, by linarith, by linarith, hx0, hx1, hx2⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, hx0, hx1, hx2⟩
    exact ⟨⟨h0, h1, h2, by linarith, by linarith, by linarith⟩, hx0, hx1, hx2⟩

/-- Printed objective vector `(73.7, 55.8, 39.61)` for the wind–solar–geothermal linear program. -/
def model8PrintedCost : Fin 3 → ℝ := fun j ↦ match j.1 with | 0 => 73.7 | 1 => 55.8 | _ => 39.61

lemma model8PrintedCost_def :
    model8PrintedCost = fun j : Fin 3 ↦ match j.1 with | 0 => 73.7 | 1 => 55.8 | _ => 39.61 := rfl

@[simp, grind =] lemma model8PrintedCost_apply_zero : model8PrintedCost 0 = 73.7 := rfl
@[simp, grind =] lemma model8PrintedCost_apply_one : model8PrintedCost 1 = 55.8 := rfl
@[simp, grind =] lemma model8PrintedCost_apply_two : model8PrintedCost 2 = 39.61 := rfl

/-- Pure-geothermal generation vector `(0, 0, 28600000)` (`6006000 / 0.21 = 28600000`), which
uniquely minimizes `model8PrintedCost` over `(model8Matrix, model8Rhs)`. -/
def model8PrintedOpt : Fin 3 → ℝ := fun j ↦ match j.1 with | 0 => 0 | 1 => 0 | _ => 28600000

lemma model8PrintedOpt_def :
    model8PrintedOpt = fun j : Fin 3 ↦ match j.1 with | 0 => 0 | 1 => 0 | _ => 28600000 := rfl

@[simp, grind =] lemma model8PrintedOpt_apply_zero : model8PrintedOpt 0 = 0 := rfl
@[simp, grind =] lemma model8PrintedOpt_apply_one : model8PrintedOpt 1 = 0 := rfl
@[simp, grind =] lemma model8PrintedOpt_apply_two : model8PrintedOpt 2 = 28600000 := rfl

/-- Optimal dual multiplier vector `(0, 0, 3961 / 21, 0, 0, 0)` for the printed geothermal
objective. -/
noncomputable def model8PrintedDualOpt : Fin 6 → ℝ :=
  fun i ↦ match i.1 with | 2 => 3961 / 21 | _ => 0

lemma model8PrintedDualOpt_def :
    model8PrintedDualOpt = fun i : Fin 6 ↦ match i.1 with | 2 => 3961 / 21 | _ => 0 := rfl

@[simp, grind =] lemma model8PrintedDualOpt_apply (i : Fin 6) :
    model8PrintedDualOpt i = match i.1 with | 2 => 3961 / 21 | _ => 0 := rfl

private lemma model8Printed_cert :
    LinearProgramming.IsIneqDualOptimal model8Matrix model8Rhs model8PrintedCost
      model8PrintedDualOpt ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model8Matrix model8Rhs model8PrintedCost x ↔
        x = model8PrintedOpt := by
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_model8_iff]; norm_num
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, sum_fin6, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin6]
  · intro x hcs1 hcs2
    have c0 := hcs1 0; have c1 := hcs1 1; have r2 := hcs2 2
    norm_num [Matrix.mulVec, dotProduct, sum_fin3, sum_fin6, Matrix.transpose_apply] at c0 c1 r2
    funext j; fin_cases j <;> norm_num <;> linarith

/-- Dual optimality of `model8PrintedDualOpt` for `(model8Matrix, model8Rhs, model8PrintedCost)`. -/
theorem isIneqDualOptimal_model8PrintedDualOpt :
    LinearProgramming.IsIneqDualOptimal model8Matrix model8Rhs model8PrintedCost
      model8PrintedDualOpt := model8Printed_cert.1

/-- Under the printed objective `model8PrintedCost = (73.7, 55.8, 39.61)`, the unique primal optimal
solution is pure geothermal `model8PrintedOpt = (0, 0, 28600000)` (with zero wind and zero solar).
-/
theorem isIneqPrimalOptimal_model8Printed_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model8Matrix model8Rhs model8PrintedCost x ↔
      x = model8PrintedOpt := model8Printed_cert.2 x

/-- Every primal optimal solution under `model8PrintedCost` uses zero wind (`x 0 = 0`) and has
optimal cost `1,132,846,000`. -/
theorem sInf_model8Printed_eq :
    (∀ x, LinearProgramming.IsIneqPrimalOptimal model8Matrix model8Rhs model8PrintedCost x →
      x 0 = 0 ∧ x 1 = 0) ∧
      sInf ((model8PrintedCost ⬝ᵥ ·) '' {x : Fin 3 → ℝ |
        LinearProgramming.IsIneqPrimalFeasible model8Matrix model8Rhs x}) = 1132846000 := by
  refine ⟨fun x hx ↦ ?_, sInf_eq_of_opt (isIneqPrimalOptimal_model8Printed_iff.mpr rfl) ?_⟩
  · rw [isIneqPrimalOptimal_model8Printed_iff.mp hx]; exact ⟨rfl, rfl⟩
  · norm_num [dotProduct, sum_fin3]

/-- Levelized cost vector `(37.80, 58.62, 39.61)` (in USD/MWh) for annual wind (`0`), solar (`1`),
and geothermal (`2`) generation. -/
def model8Cost : Fin 3 → ℝ := fun j ↦ match j.1 with | 0 => 37.80 | 1 => 58.62 | _ => 39.61

lemma model8Cost_def :
    model8Cost = fun j : Fin 3 ↦ match j.1 with | 0 => 37.80 | 1 => 58.62 | _ => 39.61 := rfl

@[simp, grind =] lemma model8Cost_apply_zero : model8Cost 0 = 37.80 := rfl
@[simp, grind =] lemma model8Cost_apply_one : model8Cost 1 = 58.62 := rfl
@[simp, grind =] lemma model8Cost_apply_two : model8Cost 2 = 39.61 := rfl

/-- Unique primal optimal mixed wind–geothermal generation vector
`(9307200000 / 1741, 0, 38907608000 / 1741)` for `(model8Matrix, model8Rhs, model8Cost)`. -/
noncomputable def model8Opt : Fin 3 → ℝ :=
  fun j ↦ match j.1 with | 0 => 9307200000 / 1741 | 1 => 0 | _ => 38907608000 / 1741

lemma model8Opt_def :
    model8Opt = fun j : Fin 3 ↦ match j.1 with
      | 0 => 9307200000 / 1741 | 1 => 0 | _ => 38907608000 / 1741 := rfl

@[simp, grind =] lemma model8Opt_apply_zero : model8Opt 0 = 9307200000 / 1741 := rfl
@[simp, grind =] lemma model8Opt_apply_one : model8Opt 1 = 0 := rfl
@[simp, grind =] lemma model8Opt_apply_two : model8Opt 2 = 38907608000 / 1741 := rfl

/-- Optimal dual multiplier vector `(0, 1790216 / 43525, 157889 / 1741, 0, 0, 0)` for
`(model8Matrix, model8Rhs, model8Cost)`. -/
noncomputable def model8DualOpt : Fin 6 → ℝ :=
  fun i ↦ match i.1 with | 1 => 1790216 / 43525 | 2 => 157889 / 1741 | _ => 0

lemma model8DualOpt_def :
    model8DualOpt = fun i : Fin 6 ↦ match i.1 with
      | 1 => 1790216 / 43525 | 2 => 157889 / 1741 | _ => 0 := rfl

@[simp, grind =] lemma model8DualOpt_apply (i : Fin 6) :
    model8DualOpt i = match i.1 with
      | 1 => 1790216 / 43525 | 2 => 157889 / 1741 | _ => 0 := rfl

private lemma model8_cert :
    LinearProgramming.IsIneqDualOptimal model8Matrix model8Rhs model8Cost model8DualOpt ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model8Matrix model8Rhs model8Cost x ↔
        x = model8Opt := by
  apply primalDual_cert
  · rw [isIneqPrimalFeasible_model8_iff]; norm_num
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, sum_fin6, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin6]
  · intro x hcs1 hcs2
    have c1 := hcs1 1; have r1 := hcs2 1; have r2 := hcs2 2
    norm_num [Matrix.mulVec, dotProduct, sum_fin3, sum_fin6, Matrix.transpose_apply] at c1 r1 r2
    funext j; fin_cases j <;> norm_num <;> linarith

/-- Dual optimality of `model8DualOpt` for `(model8Matrix, model8Rhs, model8Cost)`. -/
theorem isIneqDualOptimal_model8DualOpt :
    LinearProgramming.IsIneqDualOptimal model8Matrix model8Rhs model8Cost model8DualOpt :=
  model8_cert.1

/-- Unique primal optimality characterization for the wind–solar–geothermal linear program with
levelized cost objective `model8Cost`: `x` is primal optimal iff `x = model8Opt`. -/
theorem isIneqPrimalOptimal_model8_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model8Matrix model8Rhs model8Cost x ↔ x = model8Opt :=
  model8_cert.2 x

/-- Infimal objective value `1892942512880 / 1741` of `(model8Matrix, model8Rhs, model8Cost)`. -/
theorem sInf_model8_eq :
    sInf ((model8Cost ⬝ᵥ ·) '' {x : Fin 3 → ℝ |
      LinearProgramming.IsIneqPrimalFeasible model8Matrix model8Rhs x}) = 1892942512880 / 1741 :=
  sInf_eq_of_opt (isIneqPrimalOptimal_model8_iff.mpr rfl) (by norm_num [dotProduct, sum_fin3])

/-- The levelized-cost geothermal optimum `model8Opt` combines strictly positive wind and strictly
positive geothermal generation with zero solar generation. -/
theorem model8Opt_mix_properties : 0 < model8Opt 0 ∧ model8Opt 1 = 0 ∧ 0 < model8Opt 2 := by
  norm_num

/-- Compared with the wind–solar optimum `model7RelaxedOpt`, the mixed wind–geothermal optimum
`model8Opt` achieves strictly lower levelized cost, strictly lower wind and total generation (less
early-morning overproduction), and strictly higher lifecycle emissions within the `3.578 × 10^{12}`
g CO₂ cap. -/
theorem model8Opt_comparison_model7RelaxedOpt :
    model8Cost ⬝ᵥ model8Opt < model7Cost ⬝ᵥ model7RelaxedOpt ∧
      model8Opt 0 < model7RelaxedOpt 0 ∧
      model8Opt 0 + model8Opt 1 + model8Opt 2 <
        model7RelaxedOpt 0 + model7RelaxedOpt 1 + model7RelaxedOpt 2 ∧
      4970 * model7RelaxedOpt 0 + 45000 * model7RelaxedOpt 1 <
        4970 * model8Opt 0 + 45000 * model8Opt 1 + 38000 * model8Opt 2 ∧
      4970 * model8Opt 0 + 45000 * model8Opt 1 + 38000 * model8Opt 2 < 3578000000000 := by
  norm_num [dotProduct, sum_fin3]

/-- Six-row wind–solar–geothermal constraint matrix using the unrounded prose evening geothermal
coefficient `0.2083` (`5 × 4.167%`) in place of `0.21`. -/
def model8EveningProseMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 2 ∧ j.1 = 2 then 0.2083 else model8Matrix i j

lemma model8EveningProseMatrix_def :
    model8EveningProseMatrix =
      Matrix.of fun i j ↦ if i.1 = 2 ∧ j.1 = 2 then 0.2083 else model8Matrix i j := rfl

@[simp, grind =]
lemma model8EveningProseMatrix_apply (i : Fin 6) (j : Fin 3) :
    model8EveningProseMatrix i j =
      if i.1 = 2 ∧ j.1 = 2 then 0.2083 else model8Matrix i j := rfl

/-- Unique primal optimal generation vector `(1020425600000 / 176667, 0, 3890760800000 / 176667)`
for the `0.2083` evening prose-coefficient geothermal model. -/
noncomputable def model8EveningProseOpt : Fin 3 → ℝ :=
  fun j ↦ match j.1 with
    | 0 => 1020425600000 / 176667 | 1 => 0 | _ => 3890760800000 / 176667

lemma model8EveningProseOpt_def :
    model8EveningProseOpt = fun j : Fin 3 ↦ match j.1 with
      | 0 => 1020425600000 / 176667 | 1 => 0 | _ => 3890760800000 / 176667 := rfl

@[simp, grind =] lemma model8EveningProseOpt_apply_zero :
    model8EveningProseOpt 0 = 1020425600000 / 176667 := rfl
@[simp, grind =] lemma model8EveningProseOpt_apply_one : model8EveningProseOpt 1 = 0 := rfl
@[simp, grind =] lemma model8EveningProseOpt_apply_two :
    model8EveningProseOpt 2 = 3890760800000 / 176667 := rfl

/-- Optimal dual multiplier vector `(0, 7417904 / 176667, 15788900 / 176667, 0, 0, 0)` for the
`0.2083` evening prose-coefficient geothermal model. -/
noncomputable def model8EveningProseDualOpt : Fin 6 → ℝ :=
  fun i ↦ match i.1 with | 1 => 7417904 / 176667 | 2 => 15788900 / 176667 | _ => 0

lemma model8EveningProseDualOpt_def :
    model8EveningProseDualOpt = fun i : Fin 6 ↦ match i.1 with
      | 1 => 7417904 / 176667 | 2 => 15788900 / 176667 | _ => 0 := rfl

@[simp, grind =] lemma model8EveningProseDualOpt_apply (i : Fin 6) :
    model8EveningProseDualOpt i = match i.1 with
      | 1 => 7417904 / 176667 | 2 => 15788900 / 176667 | _ => 0 := rfl

private lemma model8EveningProse_cert :
    LinearProgramming.IsIneqDualOptimal model8EveningProseMatrix model8Rhs model8Cost
      model8EveningProseDualOpt ∧
      ∀ x, LinearProgramming.IsIneqPrimalOptimal model8EveningProseMatrix model8Rhs model8Cost x ↔
        x = model8EveningProseOpt := by
  apply primalDual_cert
  · rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin6, forall_fin3]
    norm_num [Matrix.mulVec, dotProduct, sum_fin3]
  · rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin3, forall_fin6]
    norm_num [Matrix.mulVec, dotProduct, sum_fin6, Matrix.transpose_apply]
  · norm_num [dotProduct, sum_fin3, sum_fin6]
  · intro x hcs1 hcs2
    have c1 := hcs1 1; have r1 := hcs2 1; have r2 := hcs2 2
    norm_num [Matrix.mulVec, dotProduct, sum_fin3, sum_fin6, Matrix.transpose_apply] at c1 r1 r2
    funext j; fin_cases j <;> norm_num <;> linarith

/-- Dual optimality of `model8EveningProseDualOpt` for the `0.2083` evening prose-coefficient
geothermal model. -/
theorem isIneqDualOptimal_model8EveningProseDualOpt :
    LinearProgramming.IsIneqDualOptimal model8EveningProseMatrix model8Rhs model8Cost
      model8EveningProseDualOpt := model8EveningProse_cert.1

/-- Unique primal optimality characterization for the `0.2083` evening prose-coefficient geothermal
model: `x` is primal optimal iff `x = model8EveningProseOpt`. -/
theorem isIneqPrimalOptimal_model8EveningProse_iff {x : Fin 3 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal model8EveningProseMatrix model8Rhs model8Cost x ↔
      x = model8EveningProseOpt := model8EveningProse_cert.2 x

/-- Under the `0.2083` evening prose coefficient as well, the unique optimum combines strictly
positive wind and geothermal generation with zero solar and achieves strictly lower cost
(`192685122968000 / 176667`) than the wind–solar optimum `model7RelaxedOpt`. -/
theorem model8EveningProseOpt_mix_and_cost_lt :
    0 < model8EveningProseOpt 0 ∧
      model8EveningProseOpt 1 = 0 ∧
      0 < model8EveningProseOpt 2 ∧
      model8Cost ⬝ᵥ model8EveningProseOpt = 192685122968000 / 176667 ∧
      model8Cost ⬝ᵥ model8EveningProseOpt < model7Cost ⬝ᵥ model7RelaxedOpt := by
  norm_num [dotProduct, sum_fin3]

end Papers.arxiv_2311_15820
