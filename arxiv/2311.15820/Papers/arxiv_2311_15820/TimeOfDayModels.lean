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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time-of-Day Wind–Solar Linear Programs with Rooftop and Ground Space Allocation

Complete formalization under standard Lean axioms of the three-period diurnal wind–solar linear
programs for Chicago's renewable energy transition:

1. **Three-period rooftop-capped wind–solar linear program (`model5Matrix`, `model5Rhs`)**: splits
   annual energy demand into early-morning (12am–7am), daytime (7am–7pm), and evening (7pm–12am)
   generation requirements while restricting solar panels to rooftop capacity (`344,900` MWh). We
   characterize primal and dual feasibility, establish uniqueness of the primal optimal vertex
   `model5Opt = (5141640588 / 151, 344900)` and optimality of the dual multiplier certificate
   `model5DualOpt` with optimal objective value `987034689822 / 755`, verify tight daytime and
   rooftop-solar constraints alongside strict morning, evening, and annual overproduction and
   emissions bounds, and prove invariance of the unique primal optimum under the unrounded diurnal
   generation fractions (`model5Table5Matrix`).
2. **Three-period shared-land wind–solar linear program (`model6Matrix`, `model6Rhs`)**: replaces
   separate wind and rooftop-solar caps with a combined ground-plus-rooftop land-area inequality
   `1065.6 * x 0 + 204.5 * (x 1 - 2190438) ≤ 50589860000`. We prove uniqueness of the primal
   optimal vertex `model6Opt = (143803955000000 / 5920983, 24317255000000 / 5920983)` and dual
   optimality of `model6DualOpt` with optimal objective value `2287088995700000 / 1973661`, prove
   invariance under the alternative rooftop-offset and emissions right-hand side
   `model6Rooftop344900Rhs`, and establish the comparative shifts from `model5Opt` to `model6Opt`
   (more than tenfold solar expansion, lower wind and total generation, persistent early-morning
   overproduction, and cost savings strictly between `$148` million and `$150` million).

## Main declarations

- **Objective cost vector**: `timeOfDayCost`, `timeOfDayCost_dotProduct`.
- **Rooftop-capped diurnal wind–solar LP**: `model5Matrix`, `model5Rhs`,
  `isIneqPrimalFeasible_model5_iff`, `isIneqDualFeasible_model5_iff`, `model5Opt`, `model5DualOpt`,
  `isIneqPrimalOptimal_model5_iff`, `isIneqDualOptimal_model5DualOpt`, `sInf_model5_eq`,
  `model5Opt_pos`, `model5Opt_solar_rooftop_tight`, `model5Opt_daytime_tight`,
  `model5Opt_earlyMorning_overproduction`, `model5Opt_evening_overproduction`,
  `model5Opt_annual_overproduction`, `model5Opt_emissions_eq`, `model5Opt_emissions_bounds`,
  `model5Opt_emissions_lt_nonrenewable_share`, `model5Table5Matrix`,
  `isIneqPrimalOptimal_model5Table5_iff`.
- **Shared-land diurnal wind–solar LP and model comparison**: `model6Matrix`, `model6Rhs`,
  `isIneqPrimalFeasible_model6_iff`, `isIneqDualFeasible_model6_iff`, `model6Opt`, `model6DualOpt`,
  `isIneqPrimalOptimal_model6_iff`, `isIneqDualOptimal_model6DualOpt`, `sInf_model6_eq`,
  `model6Rooftop344900Rhs`, `isIneqPrimalOptimal_model6Rooftop344900_iff`,
  `model5Opt_solar_lt_model6Opt_solar`, `model5Opt_solar_tenfold_lt_model6Opt_solar`,
  `model6Opt_wind_lt_model5Opt_wind`, `model6Opt_total_lt_model5Opt_total`,
  `model6Opt_earlyMorning_overproduction`, `model6_cost_saving_eq`, `model6_cost_saving_bounds`.

## Source correspondence

Daria Soboleva, Alice Hoover, and Melinda Koelling, *"Meeting Energy Needs by Balancing Cost and
Sustainability through Linear Programming"*, `arXiv:2311.15820v1` (`arXiv:2311.15820`
`main.tex`, lines 381–651):
- `\label{section_5_model_with_three_energy_constraints}`,
  `\label{section_5_new_constraints_demand}`: diurnal production
  shares and peak monthly time-of-day demand bounds (`7.069 × 10^6`, `13.192 × 10^6`, and
  `6.006 × 10^6` MWh).
- `\label{section_5_linear_model_program}`, `\label{space_5_2}`: `timeOfDayCost`,
  `model5Matrix`, `model5Rhs`,
  `isIneqPrimalFeasible_model5_iff`, and `model5Table5Matrix`.
- `\label{section_5_results}`, `\label{tab:results_section_daytime_separate}`: `model5Opt`,
  `model5DualOpt`, `isIneqPrimalOptimal_model5_iff`, `isIneqDualOptimal_model5DualOpt`,
  `sInf_model5_eq`, `model5Opt_pos`, `model5Opt_solar_rooftop_tight`, `model5Opt_daytime_tight`,
  `model5Opt_earlyMorning_overproduction`, `model5Opt_evening_overproduction`,
  `model5Opt_annual_overproduction`, `model5Opt_emissions_eq`, `model5Opt_emissions_bounds`,
  `model5Opt_emissions_lt_nonrenewable_share`, and `isIneqPrimalOptimal_model5Table5_iff`.
- `\label{section_6_space_solar}`, `\label{space_6}`: `model6Matrix`, `model6Rhs`,
  `isIneqPrimalFeasible_model6_iff`, and `model6Rooftop344900Rhs`.
- `\label{section_6_results}`, `\label{tab:my_label}`: `model6Opt`, `model6DualOpt`,
  `isIneqPrimalOptimal_model6_iff`, `isIneqDualOptimal_model6DualOpt`, `sInf_model6_eq`,
  `isIneqPrimalOptimal_model6Rooftop344900_iff`, `model5Opt_solar_lt_model6Opt_solar`,
  `model5Opt_solar_tenfold_lt_model6Opt_solar`, `model6Opt_wind_lt_model5Opt_wind`,
  `model6Opt_total_lt_model5Opt_total`, `model6Opt_earlyMorning_overproduction`,
  `model6_cost_saving_eq`, and `model6_cost_saving_bounds`.

## Formalization Notes

1. **Typographical exponent and non-binding parameter drift (`arXiv:2311.15820v1`, Sections 5–6)**:
   Inequality `\label{emissions}` typesets `3.578 \times 10^12` without braces for the intended
   `3.578 \times 10^{12}` g CO₂ cap from Section 4; Inequalities `\label{energy_early_morning_5}`
   and `\label{energy_early_morning_6}` use `0.3760` and `0.01` whereas
   `\label{tab:production_time_day}` lists `37.69%` (`0.3769`) and `1.01%` (`0.0101`); and
   Section 6 derives the rooftop solar offset `344,900` MWh in prose before writing `2,190,438` MWh
   in `\label{space_6}` alongside emissions bound `16,325 \times 10^9` g CO₂ in
   `\label{emissions_6}`. None of these constraints are active at optimality, and
   `isIneqPrimalOptimal_model5Table5_iff` and `isIneqPrimalOptimal_model6Rooftop344900_iff` confirm
   that `model5Opt` and `model6Opt` remain the exact unique primal optimal solutions across both
   parameterizations.
2. **Magnitude of cost reduction from Section 5 to Section 6 (`arXiv:2311.15820v1`)**: the
discussion after `\label{tab:my_label}` remarks that the
   objective value decreases by `"over $150 million"`. For the displayed linear programs
   `\label{section_5_linear_model_program}` and `\label{section_6_linear_model_program}`, the exact
   optimal objective reduction is `987034689822 / 755 - 2287088995700000 / 1973661 =
   221319681195278342 / 1490114055 ≈ 148,525,329.62` USD (and the difference between the rounded
   objective totals in `\label{tab:results_section_daytime_separate}` and `\label{tab:my_label}` is
   `1,309,379,704 - 1,168,449,731 = 140,929,973` USD), which is strictly between `$148` million and
   `$150` million (`model6_cost_saving_bounds`).
3. **Emissions percentage in Section 5 (`arXiv:2311.15820v1`)**: the
   prose states that optimal emissions are `"less than 5% of our upper limit"` (`3.578 × 10^{12}`
   g CO₂) and `"1.04%"` of non-renewable baseline emissions (`17.83 × 10^{12}` g CO₂). At the
   exact optimal vertex `model5Opt`, lifecycle emissions equal `27897549222360 / 151 ≈
   184,751,981,605.03` g CO₂, which is approximately `5.164%` of `3.578 × 10^{12}` — strictly above
   `5%` and strictly below `5.2%` (`model5Opt_emissions_bounds`), while strictly below `1.04%` of
   `17.83 × 10^{12}` (`model5Opt_emissions_lt_nonrenewable_share`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_15820

/-! ### Private Two-Variable Inequality-LP Duality and Uniqueness Helpers -/

private lemma forall_fin2_iff {P : Fin 2 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma forall_fin6_iff {P : Fin 6 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma forall_fin7_iff {P : Fin 7 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma primal7_iff {p0 p1 p2 p3 p4 p5 p6 q3 q4 q5 q6 x0 x1 : Prop}
    (h3 : p3 ↔ q3) (h4 : p4 ↔ q4) (h5 : p5 ↔ q5) (h6 : p6 ↔ q6) :
    ((p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6) ∧ x0 ∧ x1) ↔
      p0 ∧ p1 ∧ p2 ∧ q3 ∧ q4 ∧ q5 ∧ q6 ∧ x0 ∧ x1 :=
  ⟨fun ⟨⟨a0, a1, a2, a3, a4, a5, a6⟩, b0, b1⟩ ↦
    ⟨a0, a1, a2, h3.mp a3, h4.mp a4, h5.mp a5, h6.mp a6, b0, b1⟩,
   fun ⟨a0, a1, a2, a3, a4, a5, a6, b0, b1⟩ ↦
    ⟨⟨a0, a1, a2, h3.mpr a3, h4.mpr a4, h5.mpr a5, h6.mpr a6⟩, b0, b1⟩⟩

private lemma primal6_iff {p0 p1 p2 p3 p4 p5 q3 q4 q5 x0 x1 : Prop}
    (h3 : p3 ↔ q3) (h4 : p4 ↔ q4) (h5 : p5 ↔ q5) :
    ((p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5) ∧ x0 ∧ x1) ↔
      p0 ∧ p1 ∧ p2 ∧ q3 ∧ q4 ∧ q5 ∧ x0 ∧ x1 :=
  ⟨fun ⟨⟨a0, a1, a2, a3, a4, a5⟩, b0, b1⟩ ↦
    ⟨a0, a1, a2, h3.mp a3, h4.mp a4, h5.mp a5, b0, b1⟩,
   fun ⟨a0, a1, a2, a3, a4, a5, b0, b1⟩ ↦
    ⟨⟨a0, a1, a2, h3.mpr a3, h4.mpr a4, h5.mpr a5⟩, b0, b1⟩⟩

private lemma mulVec_fin2_apply {m : Type*} (A : Matrix m (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : m) :
    (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]
private lemma dotProduct_fin6 (u v : Fin 6 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 := by
  simp [dotProduct, Fin.sum_univ_six]
private lemma dotProduct_fin7 (u v : Fin 7 → ℝ) :
    u ⬝ᵥ v =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6 := by
  simp [dotProduct, Fin.sum_univ_seven]
private lemma transpose_mulVec_fin6_apply (A : Matrix (Fin 6) (Fin 2) ℝ) (y : Fin 6 → ℝ)
    (j : Fin 2) :
    (Aᵀ *ᵥ y) j =
      A 0 j * y 0 + A 1 j * y 1 + A 2 j * y 2 + A 3 j * y 3 + A 4 j * y 4 + A 5 j * y 5 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
private lemma transpose_mulVec_fin7_apply (A : Matrix (Fin 7) (Fin 2) ℝ) (y : Fin 7 → ℝ)
    (j : Fin 2) :
    (Aᵀ *ᵥ y) j =
      A 0 j * y 0 + A 1 j * y 1 + A 2 j * y 2 + A 3 j * y 3 + A 4 j * y 4 +
        A 5 j * y 5 + A 6 j * y 6 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
private lemma isIneqPrimalOptimal_of_zero_gap {m : Type*} [Fintype m]
    {A : Matrix m (Fin 2) ℝ} {b : m → ℝ} {c x : Fin 2 → ℝ} {y : m → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible A b x)
    (hy : LinearProgramming.IsIneqDualFeasible A c y) (hgap : c ⬝ᵥ x = b ⬝ᵥ y) :
    LinearProgramming.IsIneqPrimalOptimal A b c x :=
  LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq.mpr ⟨hx, y, hy, hgap⟩
private lemma isIneqDualOptimal_of_zero_gap {m : Type*} [Fintype m]
    {A : Matrix m (Fin 2) ℝ} {b : m → ℝ} {c x : Fin 2 → ℝ} {y : m → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible A b x)
    (hy : LinearProgramming.IsIneqDualFeasible A c y) (hgap : c ⬝ᵥ x = b ⬝ᵥ y) :
    LinearProgramming.IsIneqDualOptimal A b c y :=
  LinearProgramming.isIneqDualOptimal_iff.mpr
    ⟨hy, fun _ hy' ↦ (LinearProgramming.ineq_weak_duality hx hy').trans_eq hgap⟩
private lemma sInf_eq_of_zero_gap {m : Type*} [Fintype m]
    {A : Matrix m (Fin 2) ℝ} {b : m → ℝ} {c x : Fin 2 → ℝ} {y : m → ℝ} {v : ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible A b x)
    (hy : LinearProgramming.IsIneqDualFeasible A c y) (hxc : c ⬝ᵥ x = v) (hyb : b ⬝ᵥ y = v) :
    sInf ((c ⬝ᵥ ·) '' {x' | LinearProgramming.IsIneqPrimalFeasible A b x'}) = v :=
  (isIneqPrimalOptimal_of_zero_gap hx hy (hxc.trans hyb.symm)).dotProduct_eq_sInf.symm.trans hxc
private lemma sSup_eq_of_zero_gap {m : Type*} [Fintype m]
    {A : Matrix m (Fin 2) ℝ} {b : m → ℝ} {c x : Fin 2 → ℝ} {y : m → ℝ} {v : ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible A b x)
    (hy : LinearProgramming.IsIneqDualFeasible A c y) (hxc : c ⬝ᵥ x = v) (hyb : b ⬝ᵥ y = v) :
    sSup ((b ⬝ᵥ ·) '' {y' | LinearProgramming.IsIneqDualFeasible A c y'}) = v :=
  (isIneqDualOptimal_of_zero_gap hx hy (hxc.trans hyb.symm)).dotProduct_eq_sSup.symm.trans hyb
private lemma active_row_eq_of_zero_gap {m : Type*} [Fintype m]
    {A : Matrix m (Fin 2) ℝ} {b : m → ℝ} {c x : Fin 2 → ℝ} {y : m → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible A b x)
    (hy : LinearProgramming.IsIneqDualFeasible A c y) (hgap : c ⬝ᵥ x = b ⬝ᵥ y) {i : m}
    (hi : y i ≠ 0) : A i 0 * x 0 + A i 1 * x 1 = b i := by
  have hcs := ((LinearProgramming.ineq_complementary_slackness_iff hx hy).mp hgap).2 i
  have hsub : (A *ᵥ x) i - b i = 0 := (mul_eq_zero.mp hcs).resolve_right hi
  rw [mulVec_fin2_apply] at hsub; linarith

private lemma isIneqPrimalOptimal_iff_eq_of_two_active_rows {m : Type*} [Fintype m]
    {A : Matrix m (Fin 2) ℝ} {b : m → ℝ} {c x₀ : Fin 2 → ℝ} {y : m → ℝ}
    (hx₀ : LinearProgramming.IsIneqPrimalFeasible A b x₀)
    (hy : LinearProgramming.IsIneqDualFeasible A c y)
    (hgap : c ⬝ᵥ x₀ = b ⬝ᵥ y) (i₁ i₂ : m) (hi₁ : y i₁ ≠ 0) (hi₂ : y i₂ ≠ 0)
    (hdet : A i₁ 0 * A i₂ 1 - A i₁ 1 * A i₂ 0 ≠ 0) (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal A b c x ↔ x = x₀ := by
  have hx₀_opt := isIneqPrimalOptimal_of_zero_gap hx₀ hy hgap
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hx₀_opt⟩
  have hcx : c ⬝ᵥ x = b ⬝ᵥ y :=
    (le_antisymm (hx.le_dotProduct hx₀) (hx₀_opt.le_dotProduct hx.isIneqPrimalFeasible)).trans hgap
  have heq1 := active_row_eq_of_zero_gap hx.isIneqPrimalFeasible hy hcx hi₁
  have heq2 := active_row_eq_of_zero_gap hx.isIneqPrimalFeasible hy hcx hi₂
  have heq1₀ := active_row_eq_of_zero_gap hx₀ hy hgap hi₁
  have heq2₀ := active_row_eq_of_zero_gap hx₀ hy hgap hi₂
  have hr1 : A i₁ 0 * (x 0 - x₀ 0) + A i₁ 1 * (x 1 - x₀ 1) = 0 := by linarith
  have hr2 : A i₂ 0 * (x 0 - x₀ 0) + A i₂ 1 * (x 1 - x₀ 1) = 0 := by linarith
  have hd0 : (A i₁ 0 * A i₂ 1 - A i₁ 1 * A i₂ 0) * (x 0 - x₀ 0) = 0 := by
    calc (A i₁ 0 * A i₂ 1 - A i₁ 1 * A i₂ 0) * (x 0 - x₀ 0)
        = A i₂ 1 * (A i₁ 0 * (x 0 - x₀ 0) + A i₁ 1 * (x 1 - x₀ 1)) -
            A i₁ 1 * (A i₂ 0 * (x 0 - x₀ 0) + A i₂ 1 * (x 1 - x₀ 1)) := by ring
      _ = 0 := by rw [hr1, hr2]; ring
  have hd1 : (A i₁ 0 * A i₂ 1 - A i₁ 1 * A i₂ 0) * (x 1 - x₀ 1) = 0 := by
    calc (A i₁ 0 * A i₂ 1 - A i₁ 1 * A i₂ 0) * (x 1 - x₀ 1)
        = A i₁ 0 * (A i₂ 0 * (x 0 - x₀ 0) + A i₂ 1 * (x 1 - x₀ 1)) -
            A i₂ 0 * (A i₁ 0 * (x 0 - x₀ 0) + A i₁ 1 * (x 1 - x₀ 1)) := by ring
      _ = 0 := by rw [hr1, hr2]; ring
  have hx0_eq : x 0 = x₀ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hdet)
  have hx1_eq : x 1 = x₀ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hdet)
  ext j; fin_cases j <;> assumption

/-! ### Wind–Solar Levelized Objective Cost Vector -/

/-- Levelized total cost vector (in USD per MWh) for onshore wind (`37.80`) and hybrid solar
(`58.62`) generation in the diurnal wind–solar linear programs. -/
def timeOfDayCost : Fin 2 → ℝ | 0 => 37.80 | 1 => 58.62

/-- Definitional unfolding of `timeOfDayCost`. -/
theorem timeOfDayCost_def :
    timeOfDayCost = fun j : Fin 2 ↦ match j with | 0 => (37.80 : ℝ) | 1 => 58.62 := rfl

/-- Onshore wind levelized cost coordinate of `timeOfDayCost`. -/
@[simp, grind =] theorem timeOfDayCost_zero : timeOfDayCost 0 = 37.80 := rfl
/-- Hybrid solar levelized cost coordinate of `timeOfDayCost`. -/
@[simp, grind =] theorem timeOfDayCost_one : timeOfDayCost 1 = 58.62 := rfl

/-- Explicit linear objective formula `37.80 * x 0 + 58.62 * x 1` for `timeOfDayCost ⬝ᵥ x`. -/
theorem timeOfDayCost_dotProduct (x : Fin 2 → ℝ) :
    timeOfDayCost ⬝ᵥ x = 37.80 * x 0 + 58.62 * x 1 := by
  rw [dotProduct_fin2, timeOfDayCost_zero, timeOfDayCost_one]

/-! ### Three-Period Wind–Solar Linear Program with Rooftop Solar Cap -/

/-- Constraint matrix of the seven-inequality diurnal wind–solar linear program in `A *ᵥ x ≥ b`
form, encoding early-morning, daytime, and evening demand lower bounds together with negated upper
bounds on lifecycle carbon emissions, capital budget, wind land capacity, and rooftop solar
capacity. -/
def model5Matrix : Matrix (Fin 7) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.3760 | 0, 1 => 0.01   | 1, 0 => 0.3775 | 1, 1 => 0.9797
    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 3, 0 => -4970  | 3, 1 => -45000
    | 4, 0 => -27.45 | 4, 1 => -39.12 | 5, 0 => -1     | 5, 1 => 0
    | 6, 0 => 0      | 6, 1 => -1

/-- Definitional unfolding of `model5Matrix`. -/
theorem model5Matrix_def :
    model5Matrix = Matrix.of fun (i : Fin 7) (j : Fin 2) ↦ match i, j with
      | 0, 0 => (0.3760 : ℝ) | 0, 1 => 0.01   | 1, 0 => 0.3775 | 1, 1 => 0.9797
      | 2, 0 => 0.2456       | 2, 1 => 0.01   | 3, 0 => -4970  | 3, 1 => -45000
      | 4, 0 => -27.45       | 4, 1 => -39.12 | 5, 0 => -1     | 5, 1 => 0
      | 6, 0 => 0            | 6, 1 => -1 := rfl

/-- Early-morning generation row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_zero (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 0 = 0.3760 * x 0 + 0.01 * x 1 := mulVec_fin2_apply _ _ _
/-- Daytime generation row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_one (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 1 = 0.3775 * x 0 + 0.9797 * x 1 := mulVec_fin2_apply _ _ _
/-- Evening generation row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_two (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 2 = 0.2456 * x 0 + 0.01 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated lifecycle emissions row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_three (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 3 = -4970 * x 0 + -45000 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated capital budget row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_four (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 4 = -27.45 * x 0 + -39.12 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated wind space-capacity row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_five (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 5 = -x 0 := by
  rw [mulVec_fin2_apply]; change (-1 : ℝ) * x 0 + 0 * x 1 = -x 0; ring
/-- Negated rooftop solar space-capacity row of `model5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Matrix_mulVec_six (x : Fin 2 → ℝ) :
    (model5Matrix *ᵥ x) 6 = -x 1 := by
  rw [mulVec_fin2_apply]; change (0 : ℝ) * x 0 + (-1 : ℝ) * x 1 = -x 1; ring

/-- Right-hand side vector of the seven-inequality rooftop-capped diurnal wind–solar linear program
in `A *ᵥ x ≥ b` form. -/
def model5Rhs : Fin 7 → ℝ
  | 0 => 7069000 | 1 => 13192000 | 2 => 6006000 | 3 => -3578000000000
  | 4 => -2000000000 | 5 => -47475469 | 6 => -344900

/-- Definitional unfolding of `model5Rhs`. -/
theorem model5Rhs_def :
    model5Rhs = fun i : Fin 7 ↦ match i with
      | 0 => (7069000 : ℝ) | 1 => 13192000 | 2 => 6006000 | 3 => -3578000000000
      | 4 => -2000000000 | 5 => -47475469 | 6 => -344900 := rfl

/-- Early-morning demand bound coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_zero : model5Rhs 0 = 7069000 := rfl
/-- Daytime demand bound coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_one : model5Rhs 1 = 13192000 := rfl
/-- Evening demand bound coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_two : model5Rhs 2 = 6006000 := rfl
/-- Negated lifecycle emissions cap coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_three : model5Rhs 3 = -3578000000000 := rfl
/-- Negated capital budget cap coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_four : model5Rhs 4 = -2000000000 := rfl
/-- Negated wind land-capacity coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_five : model5Rhs 5 = -47475469 := rfl
/-- Negated rooftop solar capacity coordinate of `model5Rhs`. -/
@[simp, grind =] theorem model5Rhs_six : model5Rhs 6 = -344900 := rfl

/-- Explicit inequality-by-inequality characterization of primal feasibility for the rooftop-capped
diurnal wind–solar linear program. -/
theorem isIneqPrimalFeasible_model5_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model5Matrix model5Rhs x ↔
      7069000 ≤ 0.3760 * x 0 + 0.01 * x 1 ∧ 13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 ∧
      6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 ∧ 4970 * x 0 + 45000 * x 1 ≤ 3578000000000 ∧
      27.45 * x 0 + 39.12 * x 1 ≤ 2000000000 ∧ x 0 ≤ 47475469 ∧ x 1 ≤ 344900 ∧
      0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin7_iff, forall_fin2_iff]
  simp only [model5Matrix_mulVec_zero, model5Matrix_mulVec_one, model5Matrix_mulVec_two,
    model5Matrix_mulVec_three, model5Matrix_mulVec_four, model5Matrix_mulVec_five,
    model5Matrix_mulVec_six, model5Rhs_zero, model5Rhs_one, model5Rhs_two, model5Rhs_three,
    model5Rhs_four, model5Rhs_five, model5Rhs_six]
  exact primal7_iff ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit characterization of dual feasibility for the rooftop-capped diurnal wind–solar linear
program. -/
theorem isIneqDualFeasible_model5_iff (y : Fin 7 → ℝ) :
    LinearProgramming.IsIneqDualFeasible model5Matrix timeOfDayCost y ↔
      0.3760 * y 0 + 0.3775 * y 1 + 0.2456 * y 2 - 4970 * y 3 - 27.45 * y 4 - y 5 ≤ 37.80 ∧
      0.01 * y 0 + 0.9797 * y 1 + 0.01 * y 2 - 45000 * y 3 - 39.12 * y 4 - y 6 ≤ 58.62 ∧
      0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5 ∧ 0 ≤ y 6 := by
  rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2_iff, forall_fin7_iff,
    transpose_mulVec_fin7_apply, transpose_mulVec_fin7_apply, timeOfDayCost_zero,
    timeOfDayCost_one]
  change (0.3760 * y 0 + 0.3775 * y 1 + 0.2456 * y 2 + -4970 * y 3 + -27.45 * y 4 +
        -1 * y 5 + 0 * y 6 ≤ 37.80 ∧
      0.01 * y 0 + 0.9797 * y 1 + 0.01 * y 2 + -45000 * y 3 + -39.12 * y 4 +
        0 * y 5 + -1 * y 6 ≤ 58.62) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨hc0, hc1⟩, hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
    exact ⟨by linarith, by linarith, hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
  · rintro ⟨hc0, hc1, hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
    exact ⟨⟨by linarith, by linarith⟩, hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩

/-- Unique primal optimal generation vector (in MWh/year) for the rooftop-capped diurnal wind–solar
linear program: `5141640588 / 151` MWh of wind and `344,900` MWh of rooftop solar. -/
noncomputable def model5Opt : Fin 2 → ℝ | 0 => 5141640588 / 151 | 1 => 344900

/-- Definitional unfolding of `model5Opt`. -/
theorem model5Opt_def :
    model5Opt = fun j : Fin 2 ↦ match j with | 0 => (5141640588 / 151 : ℝ) | 1 => 344900 := rfl

/-- Optimal annual wind generation coordinate of `model5Opt`. -/
@[simp, grind =] theorem model5Opt_zero : model5Opt 0 = 5141640588 / 151 := rfl
/-- Optimal annual solar generation coordinate of `model5Opt`. -/
@[simp, grind =] theorem model5Opt_one : model5Opt 1 = 344900 := rfl

/-- Optimal dual shadow-price vector for the rooftop-capped diurnal wind–solar linear program,
supported on the daytime demand row (`15120 / 151`) and rooftop solar cap row (`1490361 / 37750`).
-/
noncomputable def model5DualOpt : Fin 7 → ℝ | 1 => 15120 / 151 | 6 => 1490361 / 37750 | _ => 0

/-- Definitional unfolding of `model5DualOpt`. -/
theorem model5DualOpt_def :
    model5DualOpt = fun i : Fin 7 ↦
      match i with | 1 => (15120 / 151 : ℝ) | 6 => 1490361 / 37750 | _ => 0 := rfl

/-- Dual multiplier on the early-morning demand constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_zero : model5DualOpt 0 = 0 := rfl
/-- Dual multiplier on the daytime demand constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_one : model5DualOpt 1 = 15120 / 151 := rfl
/-- Dual multiplier on the evening demand constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_two : model5DualOpt 2 = 0 := rfl
/-- Dual multiplier on the lifecycle emissions constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_three : model5DualOpt 3 = 0 := rfl
/-- Dual multiplier on the capital budget constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_four : model5DualOpt 4 = 0 := rfl
/-- Dual multiplier on the wind space-capacity constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_five : model5DualOpt 5 = 0 := rfl
/-- Dual multiplier on the rooftop solar capacity constraint in `model5DualOpt`. -/
@[simp, grind =] theorem model5DualOpt_six : model5DualOpt 6 = 1490361 / 37750 := rfl

/-- Primal feasibility of `model5Opt` for `(model5Matrix, model5Rhs)`. -/
theorem isIneqPrimalFeasible_model5Opt :
    LinearProgramming.IsIneqPrimalFeasible model5Matrix model5Rhs model5Opt := by
  rw [isIneqPrimalFeasible_model5_iff]; norm_num
/-- Dual feasibility of `model5DualOpt` for `(model5Matrix, timeOfDayCost)`. -/
theorem isIneqDualFeasible_model5DualOpt :
    LinearProgramming.IsIneqDualFeasible model5Matrix timeOfDayCost model5DualOpt := by
  rw [isIneqDualFeasible_model5_iff]; norm_num
/-- Exact primal objective value `987034689822 / 755` USD at `model5Opt`. -/
theorem model5Opt_objective_eq : timeOfDayCost ⬝ᵥ model5Opt = 987034689822 / 755 := by
  rw [timeOfDayCost_dotProduct]; norm_num
/-- Exact dual objective value `987034689822 / 755` USD at `model5DualOpt`. -/
@[simp] theorem model5DualOpt_objective_eq : model5Rhs ⬝ᵥ model5DualOpt = 987034689822 / 755 := by
  rw [dotProduct_fin7]; norm_num
/-- Primal optimality of `model5Opt` for the rooftop-capped diurnal wind–solar linear program. -/
theorem isIneqPrimalOptimal_model5Opt :
    LinearProgramming.IsIneqPrimalOptimal model5Matrix model5Rhs timeOfDayCost model5Opt :=
  isIneqPrimalOptimal_of_zero_gap isIneqPrimalFeasible_model5Opt isIneqDualFeasible_model5DualOpt
    (model5Opt_objective_eq.trans model5DualOpt_objective_eq.symm)
/-- Complete characterization of primal optimal solutions of the rooftop-capped diurnal wind–solar
linear program: `model5Opt` is the unique optimal vertex. -/
theorem isIneqPrimalOptimal_model5_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal model5Matrix model5Rhs timeOfDayCost x ↔ x = model5Opt :=
  isIneqPrimalOptimal_iff_eq_of_two_active_rows isIneqPrimalFeasible_model5Opt
    isIneqDualFeasible_model5DualOpt
    (model5Opt_objective_eq.trans model5DualOpt_objective_eq.symm) 1 6
    (by norm_num) (by norm_num) (by change (0.3775 : ℝ) * (-1) - 0.9797 * 0 ≠ 0; norm_num) x
/-- Dual optimality of `model5DualOpt` for the rooftop-capped diurnal wind–solar linear program. -/
theorem isIneqDualOptimal_model5DualOpt :
    LinearProgramming.IsIneqDualOptimal model5Matrix model5Rhs timeOfDayCost model5DualOpt :=
  isIneqDualOptimal_of_zero_gap isIneqPrimalFeasible_model5Opt isIneqDualFeasible_model5DualOpt
    (model5Opt_objective_eq.trans model5DualOpt_objective_eq.symm)
/-- Exact infimal total levelized cost `987034689822 / 755` USD of the rooftop-capped diurnal
wind–solar linear program. -/
theorem sInf_model5_eq :
    sInf ((timeOfDayCost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model5Matrix model5Rhs x}) =
      987034689822 / 755 :=
  sInf_eq_of_zero_gap isIneqPrimalFeasible_model5Opt isIneqDualFeasible_model5DualOpt
    model5Opt_objective_eq model5DualOpt_objective_eq
/-- Exact supremal dual objective value `987034689822 / 755` USD of the rooftop-capped diurnal
wind–solar linear program. -/
theorem sSup_model5Dual_eq :
    sSup ((model5Rhs ⬝ᵥ ·) ''
      {y | LinearProgramming.IsIneqDualFeasible model5Matrix timeOfDayCost y}) =
      987034689822 / 755 :=
  sSup_eq_of_zero_gap isIneqPrimalFeasible_model5Opt isIneqDualFeasible_model5DualOpt
    model5Opt_objective_eq model5DualOpt_objective_eq

/-! ### Structural Properties and Parameter Invariance of the Rooftop-Capped Optimum -/

/-- Both onshore wind and rooftop solar generation are strictly positive at `model5Opt`. -/
theorem model5Opt_pos : 0 < model5Opt 0 ∧ 0 < model5Opt 1 := by norm_num
/-- The rooftop solar capacity cap is binding at `model5Opt`. -/
theorem model5Opt_solar_rooftop_tight : model5Opt 1 = 344900 := rfl
/-- The daytime electricity and gas demand bound (`13,192,000` MWh) is binding at `model5Opt`. -/
theorem model5Opt_daytime_tight :
    0.3775 * model5Opt 0 + 0.9797 * model5Opt 1 = 13192000 := by norm_num
/-- Early-morning generation at `model5Opt` strictly exceeds the `7,069,000` MWh requirement. -/
theorem model5Opt_earlyMorning_overproduction :
    7069000 < 0.3760 * model5Opt 0 + 0.01 * model5Opt 1 := by norm_num
/-- Evening generation at `model5Opt` strictly exceeds the `6,006,000` MWh requirement. -/
theorem model5Opt_evening_overproduction :
    6006000 < 0.2456 * model5Opt 0 + 0.01 * model5Opt 1 := by norm_num
/-- Combined annual wind and solar generation at `model5Opt` strictly exceeds the baseline
`25,621,059` MWh annual demand. -/
theorem model5Opt_annual_overproduction : 25621059 < model5Opt 0 + model5Opt 1 := by norm_num
/-- Wind land capacity is strictly slack at `model5Opt`. -/
theorem model5Opt_wind_space_strict : model5Opt 0 < 47475469 := by norm_num
/-- Exact annual levelized capital expenditure `715876999143 / 755` USD at `model5Opt`. -/
theorem model5Opt_capital_eq :
    27.45 * model5Opt 0 + 39.12 * model5Opt 1 = 715876999143 / 755 := by norm_num
/-- Capital expenditure at `model5Opt` is strictly below the `$2 × 10^9` budget limit. -/
theorem model5Opt_capital_strict :
    27.45 * model5Opt 0 + 39.12 * model5Opt 1 < 2000000000 := by norm_num
/-- Exact lifecycle carbon dioxide emissions `27897549222360 / 151` g CO₂ at `model5Opt`. -/
theorem model5Opt_emissions_eq :
    4970 * model5Opt 0 + 45000 * model5Opt 1 = 27897549222360 / 151 := by norm_num
/-- Lifecycle carbon dioxide emissions at `model5Opt` lie strictly between `5%` and `5.2%` of the
`3.578 × 10^{12}` g CO₂ emissions cap (`≈ 5.164%`). -/
theorem model5Opt_emissions_bounds :
    0.05 * 3578000000000 < 4970 * model5Opt 0 + 45000 * model5Opt 1 ∧
      4970 * model5Opt 0 + 45000 * model5Opt 1 < 0.052 * 3578000000000 := by norm_num
/-- Lifecycle carbon dioxide emissions at `model5Opt` are strictly below `1.04%` of the
`17.83 × 10^{12}` g CO₂ non-renewable baseline emissions (`≈ 1.036%`). -/
theorem model5Opt_emissions_lt_nonrenewable_share :
    4970 * model5Opt 0 + 45000 * model5Opt 1 < 0.0104 * 17830000000000 := by norm_num

/-- Perturbed constraint matrix for the rooftop-capped diurnal wind–solar linear program using the
unrounded diurnal generation shares `0.3769` (early-morning wind) and `0.0101` (early-morning and
evening solar). -/
def model5Table5Matrix : Matrix (Fin 7) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.3769 | 0, 1 => 0.0101 | 1, 0 => 0.3775 | 1, 1 => 0.9797
    | 2, 0 => 0.2456 | 2, 1 => 0.0101 | 3, 0 => -4970  | 3, 1 => -45000
    | 4, 0 => -27.45 | 4, 1 => -39.12 | 5, 0 => -1     | 5, 1 => 0
    | 6, 0 => 0      | 6, 1 => -1
/-- Definitional unfolding of `model5Table5Matrix`. -/
theorem model5Table5Matrix_def :
    model5Table5Matrix = Matrix.of fun (i : Fin 7) (j : Fin 2) ↦ match i, j with
      | 0, 0 => (0.3769 : ℝ) | 0, 1 => 0.0101 | 1, 0 => 0.3775 | 1, 1 => 0.9797
      | 2, 0 => 0.2456       | 2, 1 => 0.0101 | 3, 0 => -4970  | 3, 1 => -45000
      | 4, 0 => -27.45       | 4, 1 => -39.12 | 5, 0 => -1     | 5, 1 => 0
      | 6, 0 => 0            | 6, 1 => -1 := rfl
/-- Early-morning generation row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_zero (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 0 = 0.3769 * x 0 + 0.0101 * x 1 := mulVec_fin2_apply _ _ _
/-- Daytime generation row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_one (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 1 = 0.3775 * x 0 + 0.9797 * x 1 := mulVec_fin2_apply _ _ _
/-- Evening generation row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_two (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 2 = 0.2456 * x 0 + 0.0101 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated lifecycle emissions row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_three (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 3 = -4970 * x 0 + -45000 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated capital budget row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_four (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 4 = -27.45 * x 0 + -39.12 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated wind space-capacity row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_five (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 5 = -x 0 := by
  rw [mulVec_fin2_apply]; change (-1 : ℝ) * x 0 + 0 * x 1 = -x 0; ring
/-- Negated rooftop solar space-capacity row of `model5Table5Matrix *ᵥ x`. -/
@[simp, grind =] theorem model5Table5Matrix_mulVec_six (x : Fin 2 → ℝ) :
    (model5Table5Matrix *ᵥ x) 6 = -x 1 := by
  rw [mulVec_fin2_apply]; change (0 : ℝ) * x 0 + (-1 : ℝ) * x 1 = -x 1; ring
/-- Explicit primal feasibility characterization for `model5Table5Matrix`. -/
theorem isIneqPrimalFeasible_model5Table5_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model5Table5Matrix model5Rhs x ↔
      7069000 ≤ 0.3769 * x 0 + 0.0101 * x 1 ∧ 13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 ∧
      6006000 ≤ 0.2456 * x 0 + 0.0101 * x 1 ∧ 4970 * x 0 + 45000 * x 1 ≤ 3578000000000 ∧
      27.45 * x 0 + 39.12 * x 1 ≤ 2000000000 ∧ x 0 ≤ 47475469 ∧ x 1 ≤ 344900 ∧
      0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin7_iff, forall_fin2_iff]
  simp only [model5Table5Matrix_mulVec_zero, model5Table5Matrix_mulVec_one,
    model5Table5Matrix_mulVec_two, model5Table5Matrix_mulVec_three, model5Table5Matrix_mulVec_four,
    model5Table5Matrix_mulVec_five, model5Table5Matrix_mulVec_six, model5Rhs_zero, model5Rhs_one,
    model5Rhs_two, model5Rhs_three, model5Rhs_four, model5Rhs_five, model5Rhs_six]
  exact primal7_iff ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Primal feasibility of `model5Opt` under the unrounded diurnal shares `model5Table5Matrix`. -/
theorem isIneqPrimalFeasible_model5Table5_model5Opt :
    LinearProgramming.IsIneqPrimalFeasible model5Table5Matrix model5Rhs model5Opt := by
  rw [isIneqPrimalFeasible_model5Table5_iff]; norm_num
/-- Dual feasibility of `model5DualOpt` under the unrounded diurnal shares `model5Table5Matrix`. -/
theorem isIneqDualFeasible_model5Table5_model5DualOpt :
    LinearProgramming.IsIneqDualFeasible model5Table5Matrix timeOfDayCost model5DualOpt := by
  rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2_iff, forall_fin7_iff,
    transpose_mulVec_fin7_apply, transpose_mulVec_fin7_apply]
  change (0.3769 * model5DualOpt 0 + 0.3775 * model5DualOpt 1 + 0.2456 * model5DualOpt 2 +
        -4970 * model5DualOpt 3 + -27.45 * model5DualOpt 4 +
        -1 * model5DualOpt 5 + 0 * model5DualOpt 6 ≤ timeOfDayCost 0 ∧
      0.0101 * model5DualOpt 0 + 0.9797 * model5DualOpt 1 + 0.0101 * model5DualOpt 2 +
        -45000 * model5DualOpt 3 + -39.12 * model5DualOpt 4 +
        0 * model5DualOpt 5 + -1 * model5DualOpt 6 ≤ timeOfDayCost 1) ∧ _
  norm_num
/-- Coefficient-invariance theorem: replacing `0.3760` by `0.3769` and `0.01` by `0.0101` in the
early-morning and evening rows preserves `model5Opt` as the exact unique primal optimal solution.
-/
theorem isIneqPrimalOptimal_model5Table5_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal model5Table5Matrix model5Rhs timeOfDayCost x ↔
      x = model5Opt :=
  isIneqPrimalOptimal_iff_eq_of_two_active_rows isIneqPrimalFeasible_model5Table5_model5Opt
    isIneqDualFeasible_model5Table5_model5DualOpt
    (model5Opt_objective_eq.trans model5DualOpt_objective_eq.symm) 1 6
    (by norm_num) (by norm_num) (by change (0.3775 : ℝ) * (-1) - 0.9797 * 0 ≠ 0; norm_num) x
/-- Dual optimality of `model5DualOpt` is likewise preserved under `model5Table5Matrix`. -/
theorem isIneqDualOptimal_model5Table5_model5DualOpt :
    LinearProgramming.IsIneqDualOptimal model5Table5Matrix model5Rhs timeOfDayCost
      model5DualOpt :=
  isIneqDualOptimal_of_zero_gap isIneqPrimalFeasible_model5Table5_model5Opt
    isIneqDualFeasible_model5Table5_model5DualOpt
    (model5Opt_objective_eq.trans model5DualOpt_objective_eq.symm)
/-- The optimal value `987034689822 / 755` USD is invariant under `model5Table5Matrix`. -/
theorem sInf_model5Table5_eq :
    sInf ((timeOfDayCost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model5Table5Matrix model5Rhs x}) =
      987034689822 / 755 :=
  sInf_eq_of_zero_gap isIneqPrimalFeasible_model5Table5_model5Opt
    isIneqDualFeasible_model5Table5_model5DualOpt model5Opt_objective_eq
    model5DualOpt_objective_eq

/-! ### Shared Ground + Rooftop Space Wind–Solar Linear Program -/

/-- Constraint matrix of the six-inequality diurnal wind–solar linear program with shared ground and
rooftop space allocation in `A *ᵥ x ≥ b` form. -/
def model6Matrix : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.3760 | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
    | 2, 0 => 0.2456 | 2, 1 => 0.01   | 3, 0 => -4970   | 3, 1 => -45000
    | 4, 0 => -27.45 | 4, 1 => -39.12 | 5, 0 => -1065.6 | 5, 1 => -204.5

/-- Definitional unfolding of `model6Matrix`. -/
theorem model6Matrix_def :
    model6Matrix = Matrix.of fun (i : Fin 6) (j : Fin 2) ↦ match i, j with
      | 0, 0 => (0.3760 : ℝ) | 0, 1 => 0.01   | 1, 0 => 0.3775  | 1, 1 => 0.9797
      | 2, 0 => 0.2456       | 2, 1 => 0.01   | 3, 0 => -4970   | 3, 1 => -45000
      | 4, 0 => -27.45       | 4, 1 => -39.12 | 5, 0 => -1065.6 | 5, 1 => -204.5 := rfl

/-- Early-morning generation row of `model6Matrix *ᵥ x`. -/
@[simp, grind =] theorem model6Matrix_mulVec_zero (x : Fin 2 → ℝ) :
    (model6Matrix *ᵥ x) 0 = 0.3760 * x 0 + 0.01 * x 1 := mulVec_fin2_apply _ _ _
/-- Daytime generation row of `model6Matrix *ᵥ x`. -/
@[simp, grind =] theorem model6Matrix_mulVec_one (x : Fin 2 → ℝ) :
    (model6Matrix *ᵥ x) 1 = 0.3775 * x 0 + 0.9797 * x 1 := mulVec_fin2_apply _ _ _
/-- Evening generation row of `model6Matrix *ᵥ x`. -/
@[simp, grind =] theorem model6Matrix_mulVec_two (x : Fin 2 → ℝ) :
    (model6Matrix *ᵥ x) 2 = 0.2456 * x 0 + 0.01 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated lifecycle emissions row of `model6Matrix *ᵥ x`. -/
@[simp, grind =] theorem model6Matrix_mulVec_three (x : Fin 2 → ℝ) :
    (model6Matrix *ᵥ x) 3 = -4970 * x 0 + -45000 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated capital budget row of `model6Matrix *ᵥ x`. -/
@[simp, grind =] theorem model6Matrix_mulVec_four (x : Fin 2 → ℝ) :
    (model6Matrix *ᵥ x) 4 = -27.45 * x 0 + -39.12 * x 1 := mulVec_fin2_apply _ _ _
/-- Negated shared ground land-area row of `model6Matrix *ᵥ x`. -/
@[simp, grind =] theorem model6Matrix_mulVec_five (x : Fin 2 → ℝ) :
    (model6Matrix *ᵥ x) 5 = -1065.6 * x 0 + -204.5 * x 1 := mulVec_fin2_apply _ _ _

/-- Right-hand side vector of the six-inequality shared-land diurnal wind–solar linear program in
`A *ᵥ x ≥ b` form, incorporating the `16,325 × 10^9` g CO₂ emissions bound and the `2,190,438` MWh
rooftop solar offset in `1065.6 * x 0 + 204.5 * (x 1 - 2190438) ≤ 50589860000`. -/
def model6Rhs : Fin 6 → ℝ
  | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
  | 3 => -16325000000000 | 4 => -2000000000 | 5 => -(50589860000 + 204.5 * 2190438)

/-- Definitional unfolding of `model6Rhs`. -/
theorem model6Rhs_def :
    model6Rhs = fun i : Fin 6 ↦ match i with
      | 0 => (7069000 : ℝ) | 1 => 13192000 | 2 => 6006000
      | 3 => -16325000000000 | 4 => -2000000000 | 5 => -(50589860000 + 204.5 * 2190438) := rfl

/-- Early-morning demand bound coordinate of `model6Rhs`. -/
@[simp, grind =] theorem model6Rhs_zero : model6Rhs 0 = 7069000 := rfl
/-- Daytime demand bound coordinate of `model6Rhs`. -/
@[simp, grind =] theorem model6Rhs_one : model6Rhs 1 = 13192000 := rfl
/-- Evening demand bound coordinate of `model6Rhs`. -/
@[simp, grind =] theorem model6Rhs_two : model6Rhs 2 = 6006000 := rfl
/-- Negated lifecycle emissions cap coordinate of `model6Rhs`. -/
@[simp, grind =] theorem model6Rhs_three : model6Rhs 3 = -16325000000000 := rfl
/-- Negated capital budget cap coordinate of `model6Rhs`. -/
@[simp, grind =] theorem model6Rhs_four : model6Rhs 4 = -2000000000 := rfl
/-- Negated shared ground-plus-rooftop land-area coordinate of `model6Rhs`. -/
@[simp, grind =] theorem model6Rhs_five : model6Rhs 5 = -(50589860000 + 204.5 * 2190438) := rfl

/-- Explicit inequality-by-inequality characterization of primal feasibility for the shared-land
diurnal wind–solar linear program. -/
theorem isIneqPrimalFeasible_model6_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x ↔
      7069000 ≤ 0.3760 * x 0 + 0.01 * x 1 ∧ 13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 ∧
      6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 ∧ 4970 * x 0 + 45000 * x 1 ≤ 16325000000000 ∧
      27.45 * x 0 + 39.12 * x 1 ≤ 2000000000 ∧
      1065.6 * x 0 + 204.5 * (x 1 - 2190438) ≤ 50589860000 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin6_iff, forall_fin2_iff]
  simp only [model6Matrix_mulVec_zero, model6Matrix_mulVec_one, model6Matrix_mulVec_two,
    model6Matrix_mulVec_three, model6Matrix_mulVec_four, model6Matrix_mulVec_five, model6Rhs_zero,
    model6Rhs_one, model6Rhs_two, model6Rhs_three, model6Rhs_four, model6Rhs_five]
  exact primal6_iff ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit characterization of dual feasibility for the shared-land diurnal wind–solar linear
program. -/
theorem isIneqDualFeasible_model6_iff (y : Fin 6 → ℝ) :
    LinearProgramming.IsIneqDualFeasible model6Matrix timeOfDayCost y ↔
      0.3760 * y 0 + 0.3775 * y 1 + 0.2456 * y 2 - 4970 * y 3 - 27.45 * y 4 - 1065.6 * y 5 ≤
        37.80 ∧
      0.01 * y 0 + 0.9797 * y 1 + 0.01 * y 2 - 45000 * y 3 - 39.12 * y 4 - 204.5 * y 5 ≤
        58.62 ∧
      0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5 := by
  rw [LinearProgramming.isIneqDualFeasible_iff, forall_fin2_iff, forall_fin6_iff,
    transpose_mulVec_fin6_apply, transpose_mulVec_fin6_apply, timeOfDayCost_zero,
    timeOfDayCost_one]
  change (0.3760 * y 0 + 0.3775 * y 1 + 0.2456 * y 2 + -4970 * y 3 + -27.45 * y 4 +
        -1065.6 * y 5 ≤ 37.80 ∧
      0.01 * y 0 + 0.9797 * y 1 + 0.01 * y 2 + -45000 * y 3 + -39.12 * y 4 +
        -204.5 * y 5 ≤ 58.62) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨hc0, hc1⟩, hy0, hy1, hy2, hy3, hy4, hy5⟩
    exact ⟨by linarith, by linarith, hy0, hy1, hy2, hy3, hy4, hy5⟩
  · rintro ⟨hc0, hc1, hy0, hy1, hy2, hy3, hy4, hy5⟩
    exact ⟨⟨by linarith, by linarith⟩, hy0, hy1, hy2, hy3, hy4, hy5⟩

/-- Unique primal optimal generation vector (in MWh/year) for the shared-land diurnal wind–solar
linear program: `143803955000000 / 5920983` MWh of wind and `24317255000000 / 5920983` MWh of
solar. -/
noncomputable def model6Opt : Fin 2 → ℝ
  | 0 => 143803955000000 / 5920983 | 1 => 24317255000000 / 5920983

/-- Definitional unfolding of `model6Opt`. -/
theorem model6Opt_def :
    model6Opt = fun j : Fin 2 ↦ match j with
      | 0 => (143803955000000 / 5920983 : ℝ) | 1 => 24317255000000 / 5920983 := rfl

/-- Optimal annual wind generation coordinate of `model6Opt`. -/
@[simp, grind =] theorem model6Opt_zero : model6Opt 0 = 143803955000000 / 5920983 := rfl
/-- Optimal annual solar generation coordinate of `model6Opt`. -/
@[simp, grind =] theorem model6Opt_one : model6Opt 1 = 24317255000000 / 5920983 := rfl

/-- Optimal dual shadow-price vector for the shared-land diurnal wind–solar linear program,
supported on the daytime (`116825600 / 1973661`) and evening (`124196750 / 1973661`) demand rows.
-/
noncomputable def model6DualOpt : Fin 6 → ℝ
  | 1 => 116825600 / 1973661 | 2 => 124196750 / 1973661 | _ => 0

/-- Definitional unfolding of `model6DualOpt`. -/
theorem model6DualOpt_def :
    model6DualOpt = fun i : Fin 6 ↦
      match i with | 1 => (116825600 / 1973661 : ℝ) | 2 => 124196750 / 1973661 | _ => 0 := rfl

/-- Dual multiplier on the early-morning demand constraint in `model6DualOpt`. -/
@[simp, grind =] theorem model6DualOpt_zero : model6DualOpt 0 = 0 := rfl
/-- Dual multiplier on the daytime demand constraint in `model6DualOpt`. -/
@[simp, grind =] theorem model6DualOpt_one : model6DualOpt 1 = 116825600 / 1973661 := rfl
/-- Dual multiplier on the evening demand constraint in `model6DualOpt`. -/
@[simp, grind =] theorem model6DualOpt_two : model6DualOpt 2 = 124196750 / 1973661 := rfl
/-- Dual multiplier on the lifecycle emissions constraint in `model6DualOpt`. -/
@[simp, grind =] theorem model6DualOpt_three : model6DualOpt 3 = 0 := rfl
/-- Dual multiplier on the capital budget constraint in `model6DualOpt`. -/
@[simp, grind =] theorem model6DualOpt_four : model6DualOpt 4 = 0 := rfl
/-- Dual multiplier on the shared ground-plus-rooftop land-area constraint in `model6DualOpt`. -/
@[simp, grind =] theorem model6DualOpt_five : model6DualOpt 5 = 0 := rfl

/-- Primal feasibility of `model6Opt` for `(model6Matrix, model6Rhs)`. -/
theorem isIneqPrimalFeasible_model6Opt :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs model6Opt := by
  rw [isIneqPrimalFeasible_model6_iff]; norm_num
/-- Dual feasibility of `model6DualOpt` for `(model6Matrix, timeOfDayCost)`. -/
theorem isIneqDualFeasible_model6DualOpt :
    LinearProgramming.IsIneqDualFeasible model6Matrix timeOfDayCost model6DualOpt := by
  rw [isIneqDualFeasible_model6_iff]; norm_num
/-- Exact primal objective value `2287088995700000 / 1973661` USD at `model6Opt`. -/
theorem model6Opt_objective_eq :
    timeOfDayCost ⬝ᵥ model6Opt = 2287088995700000 / 1973661 := by
  rw [timeOfDayCost_dotProduct]; norm_num
/-- Exact dual objective value `2287088995700000 / 1973661` USD at `model6DualOpt`. -/
@[simp] theorem model6DualOpt_objective_eq :
    model6Rhs ⬝ᵥ model6DualOpt = 2287088995700000 / 1973661 := by
  rw [dotProduct_fin6]; norm_num
/-- Primal optimality of `model6Opt` for the shared-land diurnal wind–solar linear program. -/
theorem isIneqPrimalOptimal_model6Opt :
    LinearProgramming.IsIneqPrimalOptimal model6Matrix model6Rhs timeOfDayCost model6Opt :=
  isIneqPrimalOptimal_of_zero_gap isIneqPrimalFeasible_model6Opt isIneqDualFeasible_model6DualOpt
    (model6Opt_objective_eq.trans model6DualOpt_objective_eq.symm)
/-- Complete characterization of primal optimal solutions of the shared-land diurnal wind–solar
linear program: `model6Opt` is the unique optimal vertex. -/
theorem isIneqPrimalOptimal_model6_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal model6Matrix model6Rhs timeOfDayCost x ↔ x = model6Opt :=
  isIneqPrimalOptimal_iff_eq_of_two_active_rows isIneqPrimalFeasible_model6Opt
    isIneqDualFeasible_model6DualOpt
    (model6Opt_objective_eq.trans model6DualOpt_objective_eq.symm) 1 2
    (by norm_num) (by norm_num)
    (by change (0.3775 : ℝ) * 0.01 - 0.9797 * 0.2456 ≠ 0; norm_num) x
/-- Dual optimality of `model6DualOpt` for the shared-land diurnal wind–solar linear program. -/
theorem isIneqDualOptimal_model6DualOpt :
    LinearProgramming.IsIneqDualOptimal model6Matrix model6Rhs timeOfDayCost model6DualOpt :=
  isIneqDualOptimal_of_zero_gap isIneqPrimalFeasible_model6Opt isIneqDualFeasible_model6DualOpt
    (model6Opt_objective_eq.trans model6DualOpt_objective_eq.symm)
/-- Exact infimal total levelized cost `2287088995700000 / 1973661` USD of the shared-land diurnal
wind–solar linear program. -/
theorem sInf_model6_eq :
    sInf ((timeOfDayCost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x}) =
      2287088995700000 / 1973661 :=
  sInf_eq_of_zero_gap isIneqPrimalFeasible_model6Opt isIneqDualFeasible_model6DualOpt
    model6Opt_objective_eq model6DualOpt_objective_eq
/-- Exact supremal dual objective value `2287088995700000 / 1973661` USD of the shared-land diurnal
wind–solar linear program. -/
theorem sSup_model6Dual_eq :
    sSup ((model6Rhs ⬝ᵥ ·) ''
      {y | LinearProgramming.IsIneqDualFeasible model6Matrix timeOfDayCost y}) =
      2287088995700000 / 1973661 :=
  sSup_eq_of_zero_gap isIneqPrimalFeasible_model6Opt isIneqDualFeasible_model6DualOpt
    model6Opt_objective_eq model6DualOpt_objective_eq

/-! ### Structural Properties and Rooftop-Offset Invariance of the Shared-Land Optimum -/

/-- Both wind and solar generation are strictly positive at `model6Opt`. -/
theorem model6Opt_pos : 0 < model6Opt 0 ∧ 0 < model6Opt 1 := by norm_num
/-- The daytime electricity and gas demand bound (`13,192,000` MWh) is binding at `model6Opt`. -/
theorem model6Opt_daytime_tight :
    0.3775 * model6Opt 0 + 0.9797 * model6Opt 1 = 13192000 := by norm_num
/-- The evening electricity and gas demand bound (`6,006,000` MWh) is binding at `model6Opt`. -/
theorem model6Opt_evening_tight :
    0.2456 * model6Opt 0 + 0.01 * model6Opt 1 = 6006000 := by norm_num
/-- Early-morning overproduction persists at `model6Opt` (`7,069,000` MWh strictly exceeded). -/
theorem model6Opt_earlyMorning_overproduction :
    7069000 < 0.3760 * model6Opt 0 + 0.01 * model6Opt 1 := by norm_num
/-- Annual generation at `model6Opt` strictly exceeds the `25,621,059` MWh baseline requirement. -/
theorem model6Opt_annual_overproduction : 25621059 < model6Opt 0 + model6Opt 1 := by norm_num
/-- Even without deducting rooftop solar area, ground land use at `model6Opt` is strictly below the
`50,589,860,000` ft² Illinois land-allocation limit. -/
theorem model6Opt_unadjusted_space_strict :
    1065.6 * model6Opt 0 + 204.5 * model6Opt 1 < 50589860000 := by norm_num
/-- Lifecycle carbon dioxide emissions at `model6Opt` remain strictly below the stricter
`3.578 × 10^{12}` g CO₂ emissions target. -/
theorem model6Opt_emissions_strict :
    4970 * model6Opt 0 + 45000 * model6Opt 1 < 3578000000000 := by norm_num
/-- Capital expenditure at `model6Opt` remains strictly below the `$2 × 10^9` budget limit. -/
theorem model6Opt_capital_strict :
    27.45 * model6Opt 0 + 39.12 * model6Opt 1 < 2000000000 := by norm_num

/-- Alternative right-hand side vector for the shared-land diurnal wind–solar linear program using
the `344,900` MWh rooftop solar offset (`1065.6 * x 0 + 204.5 * (x 1 - 344900) ≤ 50589860000`) and
the stricter `3.578 × 10^{12}` g CO₂ emissions limit. -/
def model6Rooftop344900Rhs : Fin 6 → ℝ
  | 0 => 7069000 | 1 => 13192000 | 2 => 6006000
  | 3 => -3578000000000 | 4 => -2000000000 | 5 => -(50589860000 + 204.5 * 344900)
/-- Definitional unfolding of `model6Rooftop344900Rhs`. -/
theorem model6Rooftop344900Rhs_def :
    model6Rooftop344900Rhs = fun i : Fin 6 ↦ match i with
      | 0 => (7069000 : ℝ) | 1 => 13192000 | 2 => 6006000
      | 3 => -3578000000000 | 4 => -2000000000 | 5 => -(50589860000 + 204.5 * 344900) := rfl
/-- Early-morning demand bound coordinate of `model6Rooftop344900Rhs`. -/
@[simp, grind =] theorem model6Rooftop344900Rhs_zero : model6Rooftop344900Rhs 0 = 7069000 := rfl
/-- Daytime demand bound coordinate of `model6Rooftop344900Rhs`. -/
@[simp, grind =] theorem model6Rooftop344900Rhs_one : model6Rooftop344900Rhs 1 = 13192000 := rfl
/-- Evening demand bound coordinate of `model6Rooftop344900Rhs`. -/
@[simp, grind =] theorem model6Rooftop344900Rhs_two : model6Rooftop344900Rhs 2 = 6006000 := rfl
/-- Negated stricter emissions cap coordinate of `model6Rooftop344900Rhs`. -/
@[simp, grind =]
theorem model6Rooftop344900Rhs_three : model6Rooftop344900Rhs 3 = -3578000000000 := rfl
/-- Negated capital budget cap coordinate of `model6Rooftop344900Rhs`. -/
@[simp, grind =]
theorem model6Rooftop344900Rhs_four : model6Rooftop344900Rhs 4 = -2000000000 := rfl
/-- Negated shared-land coordinate of `model6Rooftop344900Rhs` with `344,900` MWh rooftop offset. -/
@[simp, grind =] theorem model6Rooftop344900Rhs_five :
    model6Rooftop344900Rhs 5 = -(50589860000 + 204.5 * 344900) := rfl
/-- Explicit primal feasibility characterization under `model6Rooftop344900Rhs`. -/
theorem isIneqPrimalFeasible_model6Rooftop344900_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rooftop344900Rhs x ↔
      7069000 ≤ 0.3760 * x 0 + 0.01 * x 1 ∧ 13192000 ≤ 0.3775 * x 0 + 0.9797 * x 1 ∧
      6006000 ≤ 0.2456 * x 0 + 0.01 * x 1 ∧ 4970 * x 0 + 45000 * x 1 ≤ 3578000000000 ∧
      27.45 * x 0 + 39.12 * x 1 ≤ 2000000000 ∧
      1065.6 * x 0 + 204.5 * (x 1 - 344900) ≤ 50589860000 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, forall_fin6_iff, forall_fin2_iff]
  simp only [model6Matrix_mulVec_zero, model6Matrix_mulVec_one, model6Matrix_mulVec_two,
    model6Matrix_mulVec_three, model6Matrix_mulVec_four, model6Matrix_mulVec_five,
    model6Rooftop344900Rhs_zero, model6Rooftop344900Rhs_one, model6Rooftop344900Rhs_two,
    model6Rooftop344900Rhs_three, model6Rooftop344900Rhs_four, model6Rooftop344900Rhs_five]
  exact primal6_iff ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Primal feasibility of `model6Opt` under `model6Rooftop344900Rhs`. -/
theorem isIneqPrimalFeasible_model6Rooftop344900_model6Opt :
    LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rooftop344900Rhs model6Opt := by
  rw [isIneqPrimalFeasible_model6Rooftop344900_iff]; norm_num
/-- Exact dual objective value `2287088995700000 / 1973661` USD of `model6DualOpt` against
`model6Rooftop344900Rhs`. -/
@[simp] theorem model6Rooftop344900Rhs_dotProduct_model6DualOpt :
    model6Rooftop344900Rhs ⬝ᵥ model6DualOpt = 2287088995700000 / 1973661 := by
  rw [dotProduct_fin6]; norm_num
/-- Right-hand-side invariance theorem: replacing the `2,190,438` MWh rooftop solar offset by
`344,900` MWh and tightening the emissions bound from `16,325 × 10^9` to `3.578 × 10^{12}` g CO₂
preserves `model6Opt` as the exact unique primal optimal solution. -/
theorem isIneqPrimalOptimal_model6Rooftop344900_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal model6Matrix model6Rooftop344900Rhs timeOfDayCost x ↔
      x = model6Opt :=
  isIneqPrimalOptimal_iff_eq_of_two_active_rows isIneqPrimalFeasible_model6Rooftop344900_model6Opt
    isIneqDualFeasible_model6DualOpt
    (model6Opt_objective_eq.trans model6Rooftop344900Rhs_dotProduct_model6DualOpt.symm) 1 2
    (by norm_num) (by norm_num)
    (by change (0.3775 : ℝ) * 0.01 - 0.9797 * 0.2456 ≠ 0; norm_num) x
/-- Dual optimality of `model6DualOpt` is preserved under `model6Rooftop344900Rhs`. -/
theorem isIneqDualOptimal_model6Rooftop344900_model6DualOpt :
    LinearProgramming.IsIneqDualOptimal model6Matrix model6Rooftop344900Rhs timeOfDayCost
      model6DualOpt :=
  isIneqDualOptimal_of_zero_gap isIneqPrimalFeasible_model6Rooftop344900_model6Opt
    isIneqDualFeasible_model6DualOpt
    (model6Opt_objective_eq.trans model6Rooftop344900Rhs_dotProduct_model6DualOpt.symm)
/-- The optimal value `2287088995700000 / 1973661` USD is invariant under
`model6Rooftop344900Rhs`. -/
theorem sInf_model6Rooftop344900_eq :
    sInf ((timeOfDayCost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rooftop344900Rhs x}) =
      2287088995700000 / 1973661 :=
  sInf_eq_of_zero_gap isIneqPrimalFeasible_model6Rooftop344900_model6Opt
    isIneqDualFeasible_model6DualOpt model6Opt_objective_eq
    model6Rooftop344900Rhs_dotProduct_model6DualOpt

/-! ### Comparative Theorems Between Shared-Land and Rooftop-Capped Optima -/

/-- Allowing ground-mounted solar panels strictly increases optimal annual solar generation from
`model5Opt 1` to `model6Opt 1`. -/
theorem model5Opt_solar_lt_model6Opt_solar : model5Opt 1 < model6Opt 1 := by norm_num
/-- Optimal annual solar generation increases more than tenfold when moving from rooftop-only
capacity (`model5Opt 1 = 344,900` MWh) to shared ground space (`model6Opt 1 ≈ 4,106,962` MWh). -/
theorem model5Opt_solar_tenfold_lt_model6Opt_solar : 10 * model5Opt 1 < model6Opt 1 := by norm_num
/-- Allowing ground-mounted solar panels strictly reduces optimal annual wind generation from
`model5Opt 0` to `model6Opt 0`. -/
theorem model6Opt_wind_lt_model5Opt_wind : model6Opt 0 < model5Opt 0 := by norm_num
/-- Allowing ground-mounted solar panels strictly reduces total annual generation (mitigating annual
overproduction) from `model5Opt 0 + model5Opt 1` to `model6Opt 0 + model6Opt 1`. -/
theorem model6Opt_total_lt_model5Opt_total :
    model6Opt 0 + model6Opt 1 < model5Opt 0 + model5Opt 1 := by norm_num
/-- Allowing ground-mounted solar panels strictly reduces upfront infrastructure capital cost from
`model5Opt` to `model6Opt`. -/
theorem model6Opt_capital_lt_model5Opt_capital :
    27.45 * model6Opt 0 + 39.12 * model6Opt 1 < 27.45 * model5Opt 0 + 39.12 * model5Opt 1 := by
  norm_num
/-- Shifting generation from wind to higher-emission silicon solar increases lifecycle carbon
dioxide emissions from `model5Opt` to `model6Opt` (while staying well within the emissions cap). -/
theorem model5Opt_emissions_lt_model6Opt_emissions :
    4970 * model5Opt 0 + 45000 * model5Opt 1 < 4970 * model6Opt 0 + 45000 * model6Opt 1 := by
  norm_num
/-- Exact reduction in annual levelized total cost achieved by allowing ground-mounted solar panels:
`221319681195278342 / 1490114055` USD (`≈ 148,525,329.62` USD). -/
theorem model6_cost_saving_eq :
    timeOfDayCost ⬝ᵥ model5Opt - timeOfDayCost ⬝ᵥ model6Opt =
      221319681195278342 / 1490114055 := by
  rw [model5Opt_objective_eq, model6Opt_objective_eq]; norm_num
/-- Two-sided dollar bounds on the optimal cost reduction from `model5Opt` to `model6Opt`: strictly
greater than `$148` million and strictly less than `$150` million. -/
theorem model6_cost_saving_bounds :
    148000000 < timeOfDayCost ⬝ᵥ model5Opt - timeOfDayCost ⬝ᵥ model6Opt ∧
      timeOfDayCost ⬝ᵥ model5Opt - timeOfDayCost ⬝ᵥ model6Opt < 150000000 := by
  rw [model6_cost_saving_eq]; norm_num
/-- The infimal levelized cost of the shared-land diurnal linear program is strictly smaller than
that of the rooftop-capped diurnal linear program. -/
theorem sInf_model6_lt_sInf_model5 :
    sInf ((timeOfDayCost ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible model6Matrix model6Rhs x}) <
      sInf ((timeOfDayCost ⬝ᵥ ·) ''
        {x | LinearProgramming.IsIneqPrimalFeasible model5Matrix model5Rhs x}) := by
  rw [sInf_model6_eq, sInf_model5_eq]; norm_num

end Papers.arxiv_2311_15820
