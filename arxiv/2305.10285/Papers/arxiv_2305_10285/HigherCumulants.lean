module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import Papers.arxiv_2305_10285.FluctuationBounds

import Papers.arxiv_2305_10285.CharFunAndCumulants
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Higher Cumulants, Adiabatic Scaling, and Non-Adiabatic Ratio Violations

Formalizes Section II.I of El Makouri, Slaoui, and Ahl Laamara (`arXiv:2305.10285v1`):
1. Closed-form raw moments (`moment2W`, `moment3W`, `moment4W`) and third/fourth cumulants
   (`cum3QM`, `cum4QM`, `cum3W`, `cum4W`) matching `ProbabilityTheory.cumulant` on `pathMeasure`.
2. Quasistatic/adiabatic limit (`δ = ζ = 0`): `κ_n(W) = (1 - ν₁ / ν₂)^n κ_n(Q_M)` for all `n`
   and Eq. (555) (`3434`) third/fourth-cumulant ratios.
3. Negative-temperature sign parity `κ_n(X; μ(-β)) = (-1)^n κ_n(X; μ(β))` for observables odd
   under level inversion.
4. Conditional skewness/kurtosis ratio bounds (Eqs. 576, 580, 582), proving that
   `kurt(W) ≤ kurt(Q_M)` with `κ₄(Q_M) ≠ 0` forces `0 < κ₄(Q_M)` for `0 < δ < 1/2`
   (`cum4QM_pos_of_kurt_le`, making no positivity hypothesis needed in
   `cum4_ratio_upper_of_kurt_le`), together with counterexamples refuting the unguarded Eqs.
   (576), (580), and lower Eq. (582) when `κ₃(Q_M) < 0` or `κ₄(Q_M) < 0`.
5. Strict symmetric heat-engine witnesses for both skewness/kurtosis orderings and violations of
   both `symEta^n` and `1` (Figs. 2–3), tighter-than-Otto efficiency bounds in Fig. 3(c)–(d)
   (`BOF.pdf`), and the `θ = 1/2` (`β_h = 0`) analysis showing `κ₃(W)/κ₃(Q_M) ∈ (symEta^3, 1)`
   always holds while `κ₄(W)/κ₄(Q_M) < 0` can occur.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `Papers.arxiv_2305_10285.moment2W`, `Papers.arxiv_2305_10285.moment3W`,
  `Papers.arxiv_2305_10285.moment4W`, `Papers.arxiv_2305_10285.cum3QM`,
  `Papers.arxiv_2305_10285.cum4QM`, `Papers.arxiv_2305_10285.cum3W`,
  `Papers.arxiv_2305_10285.cum4W`
* `Papers.arxiv_2305_10285.cumulant_pathHeatM_three`,
  `Papers.arxiv_2305_10285.cumulant_pathHeatM_four`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_three`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_four`
* `Papers.arxiv_2305_10285.pathWork_ae_eq_smul_pathHeatM_of_adiabatic`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_adiabatic`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_three_four_adiabatic`
* `Papers.arxiv_2305_10285.cumulant_pathMeasure_neg_beta`,
  `Papers.arxiv_2305_10285.cumulant_pathWork_pathHeatM_neg_beta`
* `Papers.arxiv_2305_10285.cum3_ratio_lower_of_skew_ge`,
  `Papers.arxiv_2305_10285.cum3_ratio_upper_of_skew_le`,
  `Papers.arxiv_2305_10285.cum4_ratio_lower_of_kurt_ge`,
  `Papers.arxiv_2305_10285.cum4QM_pos_of_kurt_le`,
  `Papers.arxiv_2305_10285.cum4_ratio_upper_of_kurt_le`
* `Papers.arxiv_2305_10285.erratum_eq576_cum3_lower_counterexample`,
  `Papers.arxiv_2305_10285.erratum_eq580_cum3_upper_counterexample`,
  `Papers.arxiv_2305_10285.erratum_eq582_cum4_lower_counterexample`
* `Papers.arxiv_2305_10285.exists_skewness_both_orders_in_heat_engine`,
  `Papers.arxiv_2305_10285.exists_kurtosis_both_orders_in_heat_engine`,
  `Papers.arxiv_2305_10285.exists_ratio_three_violates_lower_and_upper`,
  `Papers.arxiv_2305_10285.exists_ratio_four_violates_lower_and_upper`,
  `Papers.arxiv_2305_10285.bof_panel_c_tighter_otto`,
  `Papers.arxiv_2305_10285.bof_panel_d_tighter_otto`,
  `Papers.arxiv_2305_10285.cum3_ratio_bounds_at_half`,
  `Papers.arxiv_2305_10285.exists_mohanta_half_cum4_neg`

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Section II.I (Eqs. 555, 576, 580, 582, Figs. 2–3/`BOF.pdf`/
  `BOF1.pdf`, and the `θ = 1/2` / `β_h = 0` comparison).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2305_10285

open scoped Papers.arxiv_2305_10285

/-! ### Closed-form raw moments and third/fourth cumulants -/

/-- Second raw work moment `𝔼[W²]` on the 16-path TPM space. -/
def moment2W (ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  4 * ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 2 -
    2 * (1 - δ - ζ) * θ * ν₁ * ν₂ + θ * ν₂ ^ 2)

/-- Definitional expansion of `moment2W`. -/
lemma moment2W_def (ν₁ ν₂ δ ζ θ : ℝ) : moment2W ν₁ ν₂ δ ζ θ =
    4 * ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 2 -
      2 * (1 - δ - ζ) * θ * ν₁ * ν₂ + θ * ν₂ ^ 2) := by rfl

/-- Third raw work moment `𝔼[W³]` on the 16-path TPM space. -/
def moment3W (β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  8 * (-(θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 3 + 3 * (1 - δ - ζ) * θ * ν₁ ^ 2 * ν₂ -
      3 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ * ν₁ * ν₂ ^ 2 +
      (1 - 2 * δ) * θ * ν₂ ^ 3) * Real.tanh (β * ν₁)

/-- Definitional expansion of `moment3W`. -/
lemma moment3W_def (β ν₁ ν₂ δ ζ θ : ℝ) : moment3W β ν₁ ν₂ δ ζ θ =
    8 * (-(θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 3 + 3 * (1 - δ - ζ) * θ * ν₁ ^ 2 * ν₂ -
        3 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ * ν₁ * ν₂ ^ 2 +
        (1 - 2 * δ) * θ * ν₂ ^ 3) * Real.tanh (β * ν₁) := by rfl

/-- Fourth raw work moment `𝔼[W⁴]` on the 16-path TPM space. -/
def moment4W (ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  16 * ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 4 - 4 * (1 - δ - ζ) * θ * ν₁ ^ 3 * ν₂ +
    6 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ * ν₁ ^ 2 * ν₂ ^ 2 -
    4 * (1 - δ - ζ) * θ * ν₁ * ν₂ ^ 3 + θ * ν₂ ^ 4)

/-- Definitional expansion of `moment4W`. -/
lemma moment4W_def (ν₁ ν₂ δ ζ θ : ℝ) : moment4W ν₁ ν₂ δ ζ θ =
    16 * ((θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ ^ 4 - 4 * (1 - δ - ζ) * θ * ν₁ ^ 3 * ν₂ +
      6 * ((1 - δ) * (1 - ζ) + δ * ζ) * θ * ν₁ ^ 2 * ν₂ ^ 2 -
      4 * (1 - δ - ζ) * θ * ν₁ * ν₂ ^ 3 + θ * ν₂ ^ 4) := by rfl

/-- Closed-form third cumulant `⟨⟨Q_M³⟩⟩_F`. -/
def cum3QM (β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  8 * (1 - 2 * δ) * θ * ν₂ ^ 3 * Real.tanh (β * ν₁) *
    (1 - 3 * θ + 2 * (1 - 2 * δ) ^ 2 * θ ^ 2 * Real.tanh (β * ν₁) ^ 2)

/-- Definitional expansion of `cum3QM`. -/
lemma cum3QM_def (β ν₁ ν₂ δ θ : ℝ) : cum3QM β ν₁ ν₂ δ θ =
    8 * (1 - 2 * δ) * θ * ν₂ ^ 3 * Real.tanh (β * ν₁) *
      (1 - 3 * θ + 2 * (1 - 2 * δ) ^ 2 * θ ^ 2 * Real.tanh (β * ν₁) ^ 2) := by rfl

/-- Closed-form fourth cumulant `⟨⟨Q_M⁴⟩⟩_F`. -/
def cum4QM (β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  16 * θ * ν₂ ^ 4 * (1 - 3 * θ +
    4 * (3 * θ - 1) * (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2 -
    6 * (1 - 2 * δ) ^ 4 * θ ^ 3 * Real.tanh (β * ν₁) ^ 4)

/-- Definitional expansion of `cum4QM`. -/
lemma cum4QM_def (β ν₁ ν₂ δ θ : ℝ) : cum4QM β ν₁ ν₂ δ θ =
    16 * θ * ν₂ ^ 4 * (1 - 3 * θ +
      4 * (3 * θ - 1) * (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2 -
      6 * (1 - 2 * δ) ^ 4 * θ ^ 3 * Real.tanh (β * ν₁) ^ 4) := by rfl

/-- Closed-form third cumulant `⟨⟨W³⟩⟩_F`. -/
def cum3W (β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  moment3W β ν₁ ν₂ δ ζ θ - 3 * moment2W ν₁ ν₂ δ ζ θ * avgW β ν₁ ν₂ δ ζ θ +
    2 * avgW β ν₁ ν₂ δ ζ θ ^ 3

/-- Definitional expansion of `cum3W`. -/
lemma cum3W_def (β ν₁ ν₂ δ ζ θ : ℝ) : cum3W β ν₁ ν₂ δ ζ θ =
    moment3W β ν₁ ν₂ δ ζ θ - 3 * moment2W ν₁ ν₂ δ ζ θ * avgW β ν₁ ν₂ δ ζ θ +
      2 * avgW β ν₁ ν₂ δ ζ θ ^ 3 := by rfl

/-- Closed-form fourth cumulant `⟨⟨W⁴⟩⟩_F`. -/
def cum4W (β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  moment4W ν₁ ν₂ δ ζ θ - 4 * moment3W β ν₁ ν₂ δ ζ θ * avgW β ν₁ ν₂ δ ζ θ -
    3 * moment2W ν₁ ν₂ δ ζ θ ^ 2 +
    12 * moment2W ν₁ ν₂ δ ζ θ * avgW β ν₁ ν₂ δ ζ θ ^ 2 - 6 * avgW β ν₁ ν₂ δ ζ θ ^ 4

/-- Definitional expansion of `cum4W`. -/
lemma cum4W_def (β ν₁ ν₂ δ ζ θ : ℝ) : cum4W β ν₁ ν₂ δ ζ θ =
    moment4W ν₁ ν₂ δ ζ θ - 4 * moment3W β ν₁ ν₂ δ ζ θ * avgW β ν₁ ν₂ δ ζ θ -
      3 * moment2W ν₁ ν₂ δ ζ θ ^ 2 +
      12 * moment2W ν₁ ν₂ δ ζ θ * avgW β ν₁ ν₂ δ ζ θ ^ 2 - 6 * avgW β ν₁ ν₂ δ ζ θ ^ 4 := by rfl

/-! ### Path-measure cumulant derivations -/

private lemma zero_mem_int_exp_pathMeasure (μ : Measure CyclePath)
    [IsFiniteMeasure μ] (X : CyclePath → ℝ) : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  rw [show integrableExpSet X μ = Set.univ by
    ext t; simp [integrableExpSet, Integrable.of_finite], interior_univ]; trivial

private lemma gibbsPop_zero_tanh (β ν : ℝ) : gibbsPop β ν 0 = (1 - Real.tanh (β * ν)) / 2 := by
  linarith [gibbsPop_zero_add_one β ν, gibbsPop_one_sub_zero β ν]

private lemma gibbsPop_one_tanh (β ν : ℝ) : gibbsPop β ν 1 = (1 + Real.tanh (β * ν)) / 2 := by
  linarith [gibbsPop_zero_add_one β ν, gibbsPop_one_sub_zero β ν]

private lemma centralMoment_four_eq_moment (μ : Measure CyclePath) [IsProbabilityMeasure μ]
    (X : CyclePath → ℝ) :
    centralMoment X 4 μ = moment X 4 μ - 4 * moment X 3 μ * moment X 1 μ +
      6 * moment X 2 μ * moment X 1 μ ^ 2 - 3 * moment X 1 μ ^ 4 := by
  set m : ℝ := μ[X]
  have hsplit : (fun ω ↦ (X ω - m) ^ 4) = fun ω ↦
      (X ω ^ 4 - 4 * m * X ω ^ 3) + (6 * m ^ 2 * X ω ^ 2 - (4 * m ^ 3 * X ω - m ^ 4)) := by
    funext ω; ring
  change ∫ ω, (X ω - m) ^ 4 ∂μ = _
  rw [hsplit, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, moment_one X μ, moment_def, moment_def, moment_def]
  simp only [Pi.pow_apply]; dsimp only [m]; ring

private lemma moment_pathHeatM_eq (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let μ := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
    moment (pathHeatM ν₂) 1 μ = avgQM β ν₁ ν₂ δ θ ∧
      moment (pathHeatM ν₂) 2 μ = 4 * θ * ν₂ ^ 2 ∧
      moment (pathHeatM ν₂) 3 μ = 8 * (1 - 2 * δ) * θ * ν₂ ^ 3 * Real.tanh (β * ν₁) ∧
      moment (pathHeatM ν₂) 4 μ = 16 * θ * ν₂ ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [moment_def]
    simp only [Pi.pow_apply, integral_pathMeasure, pathProb_def, pathHeatM_def,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      gibbsPop_zero_tanh, gibbsPop_one_tanh, avgQM_def, levelSign_zero, levelSign_one,
      one_mul, neg_one_mul]
    ring

private lemma moment_pathWork_eq (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let μ := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
    moment (pathWork ν₁ ν₂) 1 μ = avgW β ν₁ ν₂ δ ζ θ ∧
      moment (pathWork ν₁ ν₂) 2 μ = moment2W ν₁ ν₂ δ ζ θ ∧
      moment (pathWork ν₁ ν₂) 3 μ = moment3W β ν₁ ν₂ δ ζ θ ∧
      moment (pathWork ν₁ ν₂) 4 μ = moment4W ν₁ ν₂ δ ζ θ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [moment_def]
    simp only [Pi.pow_apply, integral_pathMeasure, pathProb_def, pathWork_def,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      gibbsPop_zero_tanh, gibbsPop_one_tanh, avgW_def, moment2W_def, moment3W_def,
      moment4W_def, levelSign_zero, levelSign_one, one_mul, neg_one_mul]
    ring

/-- Third cumulant of `pathHeatM` equals `cum3QM`. -/
theorem cumulant_pathHeatM_three (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cumulant (pathHeatM ν₂) 3
      (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) =
        cum3QM β ν₁ ν₂ δ θ := by
  have ⟨hm1, hm2, hm3, _⟩ := moment_pathHeatM_eq β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
  rw [cumulant_three_eq_moment (zero_mem_int_exp_pathMeasure _ _),
    hm1, hm2, hm3, avgQM_def, cum3QM_def]; ring

/-- Fourth cumulant of `pathHeatM` equals `cum4QM`. -/
theorem cumulant_pathHeatM_four (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cumulant (pathHeatM ν₂) 4
      (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) =
        cum4QM β ν₁ ν₂ δ θ := by
  set μ := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
  have hX := zero_mem_int_exp_pathMeasure μ (pathHeatM ν₂)
  have ⟨hm1, hm2, hm3, hm4⟩ := moment_pathHeatM_eq β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
  rw [cumulant_four_eq_centralMoment hX, ← cumulant_two_eq_centralMoment hX,
    cumulant_pathHeatM_two, centralMoment_four_eq_moment, hm1, hm2, hm3, hm4,
    avgQM_def, varQM_def, cum4QM_def]; ring

/-- Third cumulant of `pathWork` equals `cum3W`. -/
theorem cumulant_pathWork_three (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cumulant (pathWork ν₁ ν₂) 3
      (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) =
        cum3W β ν₁ ν₂ δ ζ θ := by
  have ⟨hm1, hm2, hm3, _⟩ := moment_pathWork_eq β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
  rw [cumulant_three_eq_moment (zero_mem_int_exp_pathMeasure _ _),
    hm1, hm2, hm3, cum3W_def]

/-- Fourth cumulant of `pathWork` equals `cum4W`. -/
theorem cumulant_pathWork_four (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cumulant (pathWork ν₁ ν₂) 4
      (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) =
        cum4W β ν₁ ν₂ δ ζ θ := by
  set μ := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
  have hX := zero_mem_int_exp_pathMeasure μ (pathWork ν₁ ν₂)
  have ⟨hm1, hm2, hm3, hm4⟩ := moment_pathWork_eq β ν₁ ν₂ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
  rw [cumulant_four_eq_centralMoment hX, ← cumulant_two_eq_centralMoment hX,
    cumulant_pathWork_two, centralMoment_four_eq_moment, hm1, hm2, hm3, hm4,
    moment2W_def, avgW_def, varW_def, cum4W_def, moment2W_def, avgW_def]; ring

/-! ### Adiabatic scaling and negative-temperature sign parity -/

/-- In the adiabatic/quasistatic limit `δ = ζ = 0`, `pathWork =ᵐ (1 - ν₁ / ν₂) • pathHeatM`
under `pathMeasure` whenever `ν₂ ≠ 0`. -/
theorem pathWork_ae_eq_smul_pathHeatM_of_adiabatic {β ν₁ ν₂ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν₂ : ν₂ ≠ 0) :
    pathWork ν₁ ν₂ =ᵐ[pathMeasure β ν₁ 0 0 θ 1 le_rfl zero_le_one le_rfl zero_le_one
        hθ0 hθ1 (by linarith) (by linarith)]
      fun ω ↦ (1 - ν₁ / ν₂) * pathHeatM ν₂ ω := by
  set μ := pathMeasure β ν₁ 0 0 θ 1 le_rfl zero_le_one le_rfl zero_le_one
    hθ0 hθ1 (by linarith) (by linarith)
  have hnull : μ {ω : CyclePath | pathProb β ν₁ 0 0 θ 1 ω = 0} = 0 := by
    rw [show {ω : CyclePath | pathProb β ν₁ 0 0 θ 1 ω = 0} =
      ⋃ (ω : CyclePath) (_ : pathProb β ν₁ 0 0 θ 1 ω = 0), {ω} by ext ω; simp]
    exact measure_iUnion_null fun ω ↦ measure_iUnion_null fun hω ↦ by
      simp [μ, pathMeasure_singleton, hω]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra hprob
  rcases ω with ⟨n, m, k, l⟩
  have hnm : n = m := by by_contra h; exact hprob (by simp [pathProb_def, h])
  have hkl : k = l := by by_contra h; exact hprob (by simp [pathProb_def, h])
  subst hnm hkl; apply hω; simp only [pathWork_def, pathHeatM_def]; field_simp; ring

/-- Quasistatic/adiabatic cumulant scaling `κ_n(W) = (1 - ν₁ / ν₂)^n κ_n(Q_M)` for all
`n : ℕ` when `δ = ζ = 0` and `ν₂ ≠ 0`. -/
theorem cumulant_pathWork_adiabatic {β ν₁ ν₂ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν₂ : ν₂ ≠ 0) (n : ℕ) :
    cumulant (pathWork ν₁ ν₂) n (pathMeasure β ν₁ 0 0 θ 1 le_rfl zero_le_one le_rfl zero_le_one
      hθ0 hθ1 (by linarith) (by linarith)) = (1 - ν₁ / ν₂) ^ n * cumulant (pathHeatM ν₂) n
        (pathMeasure β ν₁ 0 0 θ 1 le_rfl zero_le_one le_rfl zero_le_one
          hθ0 hθ1 (by linarith) (by linarith)) := by
  rw [cumulant_congr_ae (pathWork_ae_eq_smul_pathHeatM_of_adiabatic hθ0 hθ1 hν₂) n]
  exact cumulant_const_mul (zero_mem_int_exp_pathMeasure _ _) (1 - ν₁ / ν₂) n

/-- Adiabatic third- and fourth-cumulant ratios (Eq. 555 `3434`). -/
theorem cumulant_pathWork_three_four_adiabatic {β ν₁ ν₂ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hν₂ : ν₂ ≠ 0) :
    let μ := pathMeasure β ν₁ 0 0 θ 1 le_rfl zero_le_one le_rfl zero_le_one
      hθ0 hθ1 (by linarith) (by linarith)
    cumulant (pathHeatM ν₂) 3 μ ≠ 0 → cumulant (pathHeatM ν₂) 4 μ ≠ 0 →
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ = (1 - ν₁ / ν₂) ^ 3 ∧
        cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ = (1 - ν₁ / ν₂) ^ 4 := by
  intro μ hq3 hq4
  exact ⟨by rw [cumulant_pathWork_adiabatic hθ0 hθ1 hν₂ 3, mul_div_cancel_right₀ _ hq3],
    by rw [cumulant_pathWork_adiabatic hθ0 hθ1 hν₂ 4, mul_div_cancel_right₀ _ hq4]⟩

private def flipPathLvl (ω : CyclePath) : CyclePath :=
  (1 - ω.1, 1 - ω.2.1, 1 - ω.2.2.1, 1 - ω.2.2.2)

private lemma flipPathLvl_involutive : Function.Involutive flipPathLvl := by
  rintro ⟨n, m, k, l⟩; simp only [flipPathLvl]
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;> rfl

private lemma pathProb_neg_beta_flip (β ν₁ δ ζ θ : ℝ) (ω : CyclePath) :
    pathProb (-β) ν₁ δ ζ θ 1 (flipPathLvl ω) = pathProb β ν₁ δ ζ θ 1 ω := by
  rcases ω with ⟨n, m, k, l⟩
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;>
    simp [flipPathLvl, pathProb_def, Real.cosh_neg]

private lemma pathWork_flipPathLvl (ν₁ ν₂ : ℝ) (n m k l : Fin 2) :
    pathWork ν₁ ν₂ (1 - n, 1 - m, 1 - k, 1 - l) = -pathWork ν₁ ν₂ (n, m, k, l) := by
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;> simp [pathWork_def] <;> ring

private lemma pathHeatM_flipPathLvl (ν₂ : ℝ) (n m k l : Fin 2) :
    pathHeatM ν₂ (1 - n, 1 - m, 1 - k, 1 - l) = -pathHeatM ν₂ (n, m, k, l) := by
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;> simp [pathHeatM_def] <;> ring

/-- Negative-temperature sign parity for all cumulant orders `n : ℕ`: for any observable `X`
odd under level-flipping `(n, m, k, l) ↦ (1 - n, 1 - m, 1 - k, 1 - l)`,
`κ_n(X; μ(-β)) = (-1)^n κ_n(X; μ(β))`. -/
theorem cumulant_pathMeasure_neg_beta (β ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {X : CyclePath → ℝ}
    (hX_odd : ∀ n m k l, X (1 - n, 1 - m, 1 - k, 1 - l) = -X (n, m, k, l)) (n : ℕ) :
    cumulant X n (pathMeasure (-β) ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
      (by linarith) (by linarith)) = (-1 : ℝ) ^ n * cumulant X n
        (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) := by
  set μpos := pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
  set μneg := pathMeasure (-β) ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)
  have hcgf : cgf X μneg = cgf (-X) μpos := by
    ext t; rw [cgf, cgf, mgf, mgf, integral_pathMeasure, integral_pathMeasure]
    congr 1
    let e : CyclePath ≃ CyclePath :=
      ⟨flipPathLvl, flipPathLvl, flipPathLvl_involutive, flipPathLvl_involutive⟩
    calc ∑ ω : CyclePath, pathProb (-β) ν₁ δ ζ θ 1 ω * Real.exp (t * X ω)
        = ∑ ω : CyclePath, pathProb (-β) ν₁ δ ζ θ 1 (flipPathLvl ω) *
            Real.exp (t * X (flipPathLvl ω)) := (Equiv.sum_comp e _).symm
      _ = ∑ ω : CyclePath, pathProb β ν₁ δ ζ θ 1 ω * Real.exp (t * (-X) ω) := by
          refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ _ ↦ ?_
          rw [pathProb_neg_beta_flip]; simp [flipPathLvl, hX_odd]
  rw [← cumulant_neg (zero_mem_int_exp_pathMeasure μpos X) n,
    cumulant_def, cumulant_def, hcgf]

/-- Negative-temperature parity for all cumulants of `pathWork` and `pathHeatM`. -/
theorem cumulant_pathWork_pathHeatM_neg_beta (β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    cumulant (pathWork ν₁ ν₂) n (pathMeasure (-β) ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
        (by linarith) (by linarith)) = (-1 : ℝ) ^ n * cumulant (pathWork ν₁ ν₂) n
          (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) ∧
      cumulant (pathHeatM ν₂) n (pathMeasure (-β) ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
        (by linarith) (by linarith)) = (-1 : ℝ) ^ n * cumulant (pathHeatM ν₂) n
          (pathMeasure β ν₁ δ ζ θ 1 hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (by linarith) (by linarith)) :=
  ⟨cumulant_pathMeasure_neg_beta β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 (pathWork_flipPathLvl ν₁ ν₂) n,
    cumulant_pathMeasure_neg_beta β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1
      (pathHeatM_flipPathLvl ν₂) n⟩

/-! ### Conditional bounds and strict heat-engine violation witnesses -/

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]) (Real.cosh_pos x)

private lemma tanh_half_log_three : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he_sq : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have he_pos : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  generalize Real.exp (Real.log 3 / 2) = e at he_sq he_pos ⊢; field_simp; linarith

private lemma c_sym_pos {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hθ0 : 0 < θ) :
    0 < θ + 2 * δ * (1 - δ) * (1 - 2 * θ) := by
  rw [show θ + 2 * δ * (1 - δ) * (1 - 2 * θ) = θ * (1 - 2 * δ) ^ 2 + 2 * δ * (1 - δ) by ring]
  rcases eq_or_ne (1 - 2 * δ) 0 with h0 | hne
  · have hδh : δ = 1 / 2 := by linarith
    subst hδh; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos hθ0 (sq_pos_of_ne_zero hne)) (by nlinarith)

private lemma varQM_pos {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hν₂ : ν₂ ≠ 0) : 0 < varQM β ν₁ ν₂ δ θ := by
  rw [varQM_def]
  have h1 : (1 - 2 * δ) ^ 2 * θ ≤ 1 :=
    (mul_le_of_le_one_left hθ0.le (by nlinarith : (1 - 2 * δ) ^ 2 ≤ 1)).trans hθ1
  have hlt : 0 < 1 - (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg (Real.tanh (β * ν₁))) h1, tanh_sq_lt_one (β * ν₁)]
  rw [show -4 * θ * ν₂ ^ 2 * (-1 + (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2) =
    4 * θ * ν₂ ^ 2 * (1 - (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2) by ring]
  exact mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hν₂)) hlt

private lemma rpow32_pos {x : ℝ} (hx : 0 < x) : 0 < x ^ ((3 : ℝ) / 2) :=
  Real.rpow_pos_of_pos hx _

private lemma rpow32_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; norm_num

private lemma sym_he_cum2_pos {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    0 < varQM β ν₁ ν₂ δ θ ∧ 0 < varW β ν₁ ν₂ δ δ θ ∧ 0 < symEta ν₁ ν₂ δ θ ∧
      symEta ν₁ ν₂ δ θ ^ 2 ≤ varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ ∧
      varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ < 1 := by
  have ht := tanh_pos (mul_pos hβ hν₁); have h12δ : 0 < 1 - 2 * δ := by linarith
  have hc_pos := c_sym_pos hδ0 (by linarith) hθ0
  have hW' := hW
  rw [avgW_def] at hW'
  have hcore : (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁ < (1 - 2 * δ) * θ * ν₂ := by
    rw [show 2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) *
      Real.tanh (β * ν₁) = 2 * ((1 - 2 * δ) * θ * ν₂ -
        (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) * ν₁) * Real.tanh (β * ν₁) by ring] at hW'
    nlinarith
  have hge1 : (1 - 2 * δ) * θ ≤ θ + 2 * δ * (1 - δ) * (1 - 2 * θ) := by
    linarith [show θ + 2 * δ * (1 - δ) * (1 - 2 * θ) - (1 - 2 * δ) * θ =
      2 * δ * ((1 - δ) * (1 - θ) + δ * θ) by ring,
      mul_nonneg (by linarith : 0 ≤ 2 * δ) (by nlinarith : 0 ≤ (1 - δ) * (1 - θ) + δ * θ)]
  have hν : ν₁ < ν₂ := lt_of_mul_lt_mul_left
    ((mul_le_mul_of_nonneg_right hge1 hν₁.le).trans_lt hcore) (mul_pos h12δ hθ0).le
  have hν₂ : 0 < ν₂ := lt_trans hν₁ hν
  have hvQ : 0 < varQM β ν₁ ν₂ δ θ := varQM_pos hδ0 (by linarith) hθ0 hθ1 hν₂.ne'
  have hQM : 0 < avgQM β ν₁ ν₂ δ θ := by rw [avgQM_def]; positivity
  have heta : 0 < symEta ν₁ ν₂ δ θ := by
    rw [← symEta_eq_avgW_div_avgQM hQM.ne']; exact div_pos hW hQM
  have ⟨hlo, hlt1⟩ := sym_fluctuation_ratio_bounds_heat_engine hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  exact ⟨hvQ, lt_of_lt_of_le (mul_pos (sq_pos_of_pos heta) hvQ) ((le_div_iff₀ hvQ).mp hlo),
    heta, hlo, hlt1⟩

private lemma div_swap_le {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : c / d ≤ a / b) : b / d ≤ a / c := by
  rw [div_le_div_iff₀ hd hb] at h; rw [div_le_div_iff₀ hd hc]; linarith

private lemma div_swap_le' {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a / b ≤ c / d) : a / c ≤ b / d := by
  rw [div_le_div_iff₀ hb hd] at h; rw [div_le_div_iff₀ hc hd]; linarith

/-- Conditional lower bound on the third-cumulant ratio when `skew(W) ≥ skew(Q_M)` (Eq. 576),
requiring `0 < κ₃(Q_M)`; see `erratum_eq576_cum3_lower_counterexample` for `κ₃(Q_M) < 0`. -/
theorem cum3_ratio_lower_of_skew_ge {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 (by linarith) hδ0 (by linarith) hθ0.le hθ1
      (by linarith) (by linarith)
    0 < cumulant (pathHeatM ν₂) 3 μ →
    cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) ≤
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) →
    symEta ν₁ ν₂ δ θ ^ 3 ≤
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) ∧
      (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) ≤
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ := by
  intro μ hk3Q hskew
  obtain ⟨hvQ, hvW, heta, hlo, _⟩ := sym_he_cum2_pos hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  rw [cumulant_pathWork_two, cumulant_pathHeatM_two] at hskew ⊢
  rw [Real.div_rpow hvW.le hvQ.le]
  refine ⟨?_, div_swap_le (rpow32_pos hvW) hk3Q (rpow32_pos hvQ) hskew⟩
  rw [← Real.div_rpow hvW.le hvQ.le, ← Real.rpow_natCast (symEta ν₁ ν₂ δ θ) 3,
    show ((3 : ℕ) : ℝ) = 2 * (3 / 2) by norm_num, Real.rpow_mul heta.le, Real.rpow_two]
  exact Real.rpow_le_rpow (sq_nonneg _) hlo (by norm_num)

/-- Conditional upper bound on the third-cumulant ratio when `skew(W) ≤ skew(Q_M)` (Eq. 580),
requiring `0 < κ₃(Q_M)`; see `erratum_eq580_cum3_upper_counterexample` for `κ₃(Q_M) < 0`. -/
theorem cum3_ratio_upper_of_skew_le {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 (by linarith) hδ0 (by linarith) hθ0.le hθ1
      (by linarith) (by linarith)
    0 < cumulant (pathHeatM ν₂) 3 μ →
    cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) ≤
      cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) →
    cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ ≤
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) ∧
      (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) < 1 := by
  intro μ hk3Q hskew
  obtain ⟨hvQ, hvW, _, _, hlt1⟩ := sym_he_cum2_pos hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  rw [cumulant_pathWork_two, cumulant_pathHeatM_two] at hskew ⊢
  exact ⟨by rw [Real.div_rpow hvW.le hvQ.le]
            exact div_swap_le' (rpow32_pos hvW) hk3Q (rpow32_pos hvQ) hskew,
    by simpa using
      Real.rpow_lt_rpow (div_pos hvW hvQ).le hlt1 (by norm_num : (0 : ℝ) < 3 / 2)⟩

/-- Conditional lower bound on the fourth-cumulant ratio when `kurt(W) ≥ kurt(Q_M)` (Eq. 582),
requiring `0 < κ₄(Q_M)`; see `erratum_eq582_cum4_lower_counterexample` for `κ₄(Q_M) < 0`. -/
theorem cum4_ratio_lower_of_kurt_ge {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 (by linarith) hδ0 (by linarith) hθ0.le hθ1
      (by linarith) (by linarith)
    0 < cumulant (pathHeatM ν₂) 4 μ →
    cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 ≤
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 →
    symEta ν₁ ν₂ δ θ ^ 4 ≤
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2 ∧
      (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2 ≤
        cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ := by
  intro μ hk4Q hkurt
  obtain ⟨hvQ, hvW, _, hlo, _⟩ := sym_he_cum2_pos hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  rw [cumulant_pathWork_two, cumulant_pathHeatM_two] at hkurt ⊢; rw [div_pow]
  refine ⟨?_, div_swap_le (sq_pos_of_pos hvW) hk4Q (sq_pos_of_pos hvQ) hkurt⟩
  rw [← div_pow, show symEta ν₁ ν₂ δ θ ^ 4 = (symEta ν₁ ν₂ δ θ ^ 2) ^ 2 by ring]
  nlinarith [sq_nonneg (symEta ν₁ ν₂ δ θ)]

private noncomputable def kurtPolyQ2 (R T θ : ℝ) : ℝ :=
  let R' := 1 - R; let T' := 1 - T; let θ' := 1 - θ
  8 * (2 * T' + T * R' + 2 * R * T * θ') *
      (-(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2)) +
    24 * R * T * θ * (R' ^ 2 * T' ^ 2 * 4 * θ + R' ^ 2 * T * T' * (5 * θ' + 4 * θ) +
      R' ^ 2 * T ^ 2 * 5 * θ' + R * R' * T' ^ 2 * 8 * θ +
      R * R' * T * T' * (5 * θ' ^ 2 + 17 * θ * θ' + 4 * θ ^ 2) +
      R * R' * T ^ 2 * (5 * θ' ^ 2 + 7 * θ * θ') + R ^ 2 * T' ^ 2 * 4 * θ +
      R ^ 2 * T * T' * 8 * θ * θ' + R ^ 2 * T ^ 2 * 4 * θ * θ' ^ 2)

private noncomputable def kurtPolyQ1 (R T θ : ℝ) : ℝ :=
  let R' := 1 - R; let T' := 1 - T; let θ' := 1 - θ
  8 * R' * (2 * T' + T * (1 + R)) *
      (-(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2)) +
    8 * R * θ * (R' ^ 3 * T' ^ 3 * 4 * θ + R' ^ 3 * T * T' ^ 2 * 16 * θ +
      R' ^ 3 * T ^ 2 * T' * (7 * θ' + 12 * θ) + R' ^ 3 * T ^ 3 * 7 * θ' +
      R * R' ^ 2 * T' ^ 3 * 12 * θ + R * R' ^ 2 * T * T' ^ 2 * (48 * θ * θ' + 36 * θ ^ 2) +
      R * R' ^ 2 * T ^ 2 * T' * (7 * θ' ^ 2 + 59 * θ * θ' + 20 * θ ^ 2) +
      R * R' ^ 2 * T ^ 3 * (7 * θ' ^ 2 + 22 * θ * θ' + 4 * θ ^ 2) +
      R ^ 2 * R' * T' ^ 3 * 12 * θ + R ^ 2 * R' * T * T' ^ 2 * (48 * θ * θ' + 24 * θ ^ 2) +
      R ^ 2 * R' * T ^ 2 * T' * (60 * θ * θ' ^ 2 + 56 * θ ^ 2 * θ' + 8 * θ ^ 3) +
      R ^ 2 * R' * T ^ 3 * (24 * θ * θ' ^ 2 + 8 * θ ^ 2 * θ') +
      R ^ 3 * T' ^ 3 * 4 * θ + R ^ 3 * T * T' ^ 2 * (16 * θ * θ' + 4 * θ ^ 2) +
      R ^ 3 * T ^ 2 * T' * (20 * θ * θ' ^ 2 + 8 * θ ^ 2 * θ') +
      R ^ 3 * T ^ 3 * (8 * θ * θ' ^ 3 + 4 * θ ^ 2 * θ' ^ 2))

private noncomputable def kurtPolyQ0 (R T θ : ℝ) : ℝ :=
  let R' := 1 - R; let T' := 1 - T; let θ' := 1 - θ
  2 * R' * (2 * T' + T * (1 + R)) *
      (-(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2)) +
    R * θ * (R' ^ 3 * T' ^ 3 * 4 + R' ^ 3 * T * T' ^ 2 * (8 * θ' + 20 * θ) +
      R' ^ 3 * T ^ 2 * T' * (13 * θ' + 16 * θ) + R' ^ 3 * T ^ 3 * 9 * θ' +
      R * R' ^ 2 * T' ^ 3 * 12 + R * R' ^ 2 * T * T' ^ 2 * (28 * θ' + 44 * θ) +
      R * R' ^ 2 * T ^ 2 * T' * (29 * θ' ^ 2 + 67 * θ * θ' + 32 * θ ^ 2) +
      R * R' ^ 2 * T ^ 3 * (13 * θ' ^ 2 + 19 * θ * θ' + 12 * θ ^ 2) +
      R ^ 2 * R' * T' ^ 3 * 12 + R ^ 2 * R' * T * T' ^ 2 * (32 * θ' + 28 * θ) +
      R ^ 2 * R' * T ^ 2 * T' * (28 * θ' ^ 2 + 46 * θ * θ' + 16 * θ ^ 2) +
      R ^ 2 * R' * T ^ 3 * (8 * θ' ^ 2 + 10 * θ * θ') +
      R ^ 3 * T' ^ 3 * 4 + R ^ 3 * T * T' ^ 2 * (12 * θ' + 4 * θ) +
      R ^ 3 * T ^ 2 * T' * (12 * θ' ^ 2 + 8 * θ * θ') + R ^ 3 * T ^ 3 * 4 * θ' ^ 2)

private lemma kurtPolyQ2_nonneg {R T θ : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm : 0 ≤ -(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2)) :
    0 ≤ kurtPolyQ2 R T θ := by
  have hR' : 0 ≤ 1 - R := sub_nonneg.mpr hR1
  have hT' : 0 ≤ 1 - T := sub_nonneg.mpr hT1
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  unfold kurtPolyQ2; positivity

private lemma kurtPolyQ1_nonneg {R T θ : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm : 0 ≤ -(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2)) :
    0 ≤ kurtPolyQ1 R T θ := by
  have hR' : 0 ≤ 1 - R := sub_nonneg.mpr hR1
  have hT' : 0 ≤ 1 - T := sub_nonneg.mpr hT1
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  unfold kurtPolyQ1; positivity

private lemma kurtPolyQ0_pos {R T θ : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hT0 : 0 ≤ T)
    (hT1 : T < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm : 0 < -(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2)) :
    0 < kurtPolyQ0 R T θ := by
  have hR' : 0 < 1 - R := sub_pos.mpr hR1
  have hT' : 0 < 1 - T := sub_pos.mpr hT1
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  unfold kurtPolyQ0; positivity

private lemma kurt_diff_pos_of_cum4QM_neg {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 < δ)
    (hδhalf : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ δ θ) (hk4 : cum4QM β ν₁ ν₂ δ θ < 0) :
    cum4QM β ν₁ ν₂ δ θ * varW β ν₁ ν₂ δ δ θ ^ 2 <
      cum4W β ν₁ ν₂ δ δ θ * varQM β ν₁ ν₂ δ θ ^ 2 := by
  have ⟨hvQ, _, _, _, _⟩ := sym_he_cum2_pos hδ0.le hδhalf hθ0 hθ1 hβ hν₁ hW
  have ht0 := tanh_pos (mul_pos hβ hν₁)
  have ht_sq := tanh_sq_lt_one (β * ν₁)
  set t := Real.tanh (β * ν₁)
  set r := 1 - 2 * δ
  set R := r ^ 2
  set T := t ^ 2
  set c := θ + 2 * δ * (1 - δ) * (1 - 2 * θ)
  set s := r * θ * ν₂ - c * ν₁
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hR0 : 0 < R := sq_pos_of_pos hr0
  have hR1 : R < 1 := by nlinarith
  have hT0 : 0 ≤ T := sq_nonneg t
  have hT1 : T < 1 := ht_sq
  have hν₂ : 0 < ν₂ := by
    have hs_pos : 0 < s := by
      have hW' := hW
      rw [avgW_def] at hW'
      rw [show 2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) *
        t = 2 * s * t by dsimp [s, r, c]; ring] at hW'
      exact pos_of_mul_pos_left (by nlinarith) ht0.le
    have hc0 := c_sym_pos hδ0.le (by linarith) hθ0
    nlinarith [mul_pos hr0 hθ0]
  have hs0 : 0 < s := by
    have hW' := hW
    rw [avgW_def] at hW'
    rw [show 2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * ν₁) *
      t = 2 * s * t by dsimp [s, r, c]; ring] at hW'
    nlinarith
  have hm : 0 < -(1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T - 6 * R ^ 2 * θ ^ 3 * T ^ 2) := by
    have hk4' := hk4
    rw [cum4QM_def] at hk4'
    have h4R : (1 - 2 * δ) ^ 4 = R ^ 2 := by dsimp [R, r]; ring
    have h4T : Real.tanh (β * ν₁) ^ 4 = T ^ 2 := by dsimp [T, t]; ring
    rw [h4R, h4T] at hk4'
    change 16 * θ * ν₂ ^ 4 * (1 - 3 * θ + 4 * (3 * θ - 1) * R * θ * T -
      6 * R ^ 2 * θ ^ 3 * T ^ 2) < 0 at hk4'
    have hpref : 0 < 16 * θ * ν₂ ^ 4 := by positivity
    nlinarith
  have hq2 := kurtPolyQ2_nonneg hR0.le hR1.le hT0 hT1.le hθ0.le hθ1 hm.le
  have hq1 := kurtPolyQ1_nonneg hR0.le hR1.le hT0 hT1.le hθ0.le hθ1 hm.le
  have hq0 := kurtPolyQ0_pos hR0.le hR1 hT0 hT1 hθ0.le hθ1 hm
  have hc3 : 0 ≤ 96 * R * T ^ 2 * θ * (θ - 1) * (R * T * θ - 1) := by
    have h1 : θ - 1 ≤ 0 := sub_nonpos.mpr hθ1
    have hRT : R * T ≤ 1 := by nlinarith
    have h2 : R * T * θ - 1 ≤ 0 := by nlinarith
    rw [show 96 * R * T ^ 2 * θ * (θ - 1) * (R * T * θ - 1) =
      (96 * R * T ^ 2 * θ) * ((θ - 1) * (R * T * θ - 1)) by ring]
    exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  have h2R : 0 < 2 * R * θ + 1 - R := by nlinarith
  have hid : r ^ 2 * (cum4W β ν₁ ν₂ δ δ θ * varQM β ν₁ ν₂ δ θ ^ 2 -
      cum4QM β ν₁ ν₂ δ θ * varW β ν₁ ν₂ δ δ θ ^ 2) =
      16 * ν₁ * ν₂ ^ 4 * (1 - R) *
        (96 * R * T ^ 2 * θ * (θ - 1) * (R * T * θ - 1) * s ^ 3 +
          kurtPolyQ2 R T θ * ν₁ * s ^ 2 + kurtPolyQ1 R T θ * ν₁ ^ 2 * s +
          (2 * R * θ + 1 - R) * kurtPolyQ0 R T θ * ν₁ ^ 3) := by
    rw [cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
      cum4QM_def, varQM_def, kurtPolyQ2, kurtPolyQ1, kurtPolyQ0]
    dsimp only [R, T, r, c, s, t]; ring
  have hrhs_pos : 0 < 16 * ν₁ * ν₂ ^ 4 * (1 - R) *
      (96 * R * T ^ 2 * θ * (θ - 1) * (R * T * θ - 1) * s ^ 3 +
        kurtPolyQ2 R T θ * ν₁ * s ^ 2 + kurtPolyQ1 R T θ * ν₁ ^ 2 * s +
        (2 * R * θ + 1 - R) * kurtPolyQ0 R T θ * ν₁ ^ 3) := by
    have h1R : 0 < 1 - R := sub_pos.mpr hR1
    have hterm3 : 0 < (2 * R * θ + 1 - R) * kurtPolyQ0 R T θ * ν₁ ^ 3 := by positivity
    have hsum : 0 < 96 * R * T ^ 2 * θ * (θ - 1) * (R * T * θ - 1) * s ^ 3 +
        kurtPolyQ2 R T θ * ν₁ * s ^ 2 + kurtPolyQ1 R T θ * ν₁ ^ 2 * s +
        (2 * R * θ + 1 - R) * kurtPolyQ0 R T θ * ν₁ ^ 3 := by
      have ht0' : 0 ≤ 96 * R * T ^ 2 * θ * (θ - 1) * (R * T * θ - 1) * s ^ 3 :=
        mul_nonneg hc3 (pow_nonneg hs0.le 3)
      have ht1' : 0 ≤ kurtPolyQ2 R T θ * ν₁ * s ^ 2 := by positivity
      have ht2' : 0 ≤ kurtPolyQ1 R T θ * ν₁ ^ 2 * s := by positivity
      linarith
    positivity
  have hdiff : 0 < cum4W β ν₁ ν₂ δ δ θ * varQM β ν₁ ν₂ δ θ ^ 2 -
      cum4QM β ν₁ ν₂ δ θ * varW β ν₁ ν₂ δ δ θ ^ 2 :=
    pos_of_mul_pos_right (hid.symm ▸ hrhs_pos) (sq_nonneg r)
  linarith

/-- In the strict symmetric heat-engine regime with `0 < δ`, the kurtosis ordering
`kurt(W) ≤ kurt(Q_M)` together with `κ₄(Q_M) ≠ 0` forces `0 < κ₄(Q_M)`. -/
theorem cum4QM_pos_of_kurt_le {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁)
    (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    let μ := pathMeasure β ν₁ δ δ θ 1 hδ0.le (by linarith) hδ0.le (by linarith) hθ0.le hθ1
      (by linarith) (by linarith)
    cumulant (pathHeatM ν₂) 4 μ ≠ 0 →
    cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 ≤
      cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 →
    0 < cumulant (pathHeatM ν₂) 4 μ := by
  intro μ hk4ne hkurt
  rw [cumulant_pathHeatM_four] at hk4ne ⊢
  rw [cumulant_pathWork_four, cumulant_pathWork_two, cumulant_pathHeatM_four,
    cumulant_pathHeatM_two] at hkurt
  rcases lt_trichotomy (cum4QM β ν₁ ν₂ δ θ) 0 with hk4neg | hk4zero | hk4pos
  · obtain ⟨hvQ, hvW, _, _, _⟩ := sym_he_cum2_pos hδ0.le hδhalf hθ0 hθ1 hβ hν₁ hW
    have hlt := kurt_diff_pos_of_cum4QM_neg hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW hk4neg
    rw [div_le_div_iff₀ (sq_pos_of_pos hvW) (sq_pos_of_pos hvQ)] at hkurt
    linarith
  · exact (hk4ne hk4zero).elim
  · exact hk4pos

/-- Conditional upper bound on the fourth-cumulant ratio when `kurt(W) ≤ kurt(Q_M)` and
`κ₄(Q_M) ≠ 0` (no positivity assumption on `κ₄(Q_M)` is needed). -/
theorem cum4_ratio_upper_of_kurt_le {β ν₁ ν₂ δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hν₁ : 0 < ν₁) (hW : 0 < avgW β ν₁ ν₂ δ δ θ) :
    let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 (by linarith) hδ0 (by linarith) hθ0.le hθ1
      (by linarith) (by linarith)
    cumulant (pathHeatM ν₂) 4 μ ≠ 0 →
    cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 ≤
      cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 →
    cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ ≤
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2 ∧
      (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2 < 1 := by
  intro μ hk4ne hkurt
  obtain ⟨hvQ, hvW, _, _, hlt1⟩ := sym_he_cum2_pos hδ0 hδhalf hθ0 hθ1 hβ hν₁ hW
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · have hν₂ : ν₂ ≠ 0 := by
      have hW' := hW; rw [avgW_def] at hW'; have ht := tanh_pos (mul_pos hβ hν₁)
      have : θ * ν₁ < θ * ν₂ := by nlinarith
      exact (lt_trans hν₁ (lt_of_mul_lt_mul_left this hθ0.le)).ne'
    have hc4 := cumulant_pathWork_adiabatic (β := β) (ν₁ := ν₁) hθ0.le hθ1 hν₂ 4
    have hc2 := cumulant_pathWork_adiabatic (β := β) (ν₁ := ν₁) hθ0.le hθ1 hν₂ 2
    have hdiv4 : cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ =
        (1 - ν₁ / ν₂) ^ 4 := by
      rw [hc4, mul_div_cancel_right₀ _ hk4ne]
    have hdiv2 : cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ =
        (1 - ν₁ / ν₂) ^ 2 := by
      rw [hc2, mul_div_cancel_right₀ _ (by rw [cumulant_pathHeatM_two]; exact hvQ.ne')]
    rw [hdiv4, hdiv2, show ((1 - ν₁ / ν₂) ^ 2) ^ 2 = (1 - ν₁ / ν₂) ^ 4 by ring]
    refine ⟨le_rfl, ?_⟩
    have hlt_sq : (1 - ν₁ / ν₂) ^ 2 < 1 := by
      rw [← hdiv2, cumulant_pathWork_two, cumulant_pathHeatM_two]; exact hlt1
    rw [show (1 - ν₁ / ν₂) ^ 4 = ((1 - ν₁ / ν₂) ^ 2) ^ 2 by ring]
    exact pow_lt_one₀ (sq_nonneg _) hlt_sq (by norm_num)
  · have hk4Q := cum4QM_pos_of_kurt_le hδpos hδhalf hθ0 hθ1 hβ hν₁ hW hk4ne hkurt
    rw [cumulant_pathWork_two, cumulant_pathHeatM_two] at hkurt ⊢; rw [div_pow]
    exact ⟨div_swap_le' (sq_pos_of_pos hvW) hk4Q (sq_pos_of_pos hvQ) hkurt,
      by rw [← div_pow]; exact pow_lt_one₀ (div_pos hvW hvQ).le hlt1 (by norm_num)⟩

private lemma log3_he_witness (δ θ : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ → Measure CyclePath → Prop)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hW_num : 0 < (1 - 2 * δ) * θ * 2 - (θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ)) * 1)
    (hP : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 →
      P (Real.log 3 / 2) 1 2 δ θ (pathMeasure (Real.log 3 / 2) 1 δ δ θ 1 hδ0 (by linarith)
        hδ0 (by linarith) hθ0.le hθ1.le (by linarith) (by linarith))) :
    ∃ β ν₁ ν₂ δ' θ' : ℝ, ∃ hδ0' : 0 ≤ δ', ∃ hδ1' : δ' ≤ 1, ∃ hθ0' : 0 ≤ θ', ∃ hθ1' : θ' ≤ 1,
      let μ := pathMeasure β ν₁ δ' δ' θ' 1 hδ0' hδ1' hδ0' hδ1' hθ0' hθ1'
        (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ' < 1 / 2 ∧ θ' < 1 ∧
      0 < avgQM β ν₁ ν₂ δ' θ' ∧ avgQT β ν₁ δ' δ' θ' < 0 ∧ 0 < avgW β ν₁ ν₂ δ' δ' θ' ∧
      P β ν₁ ν₂ δ' θ' μ := by
  have ht : Real.tanh ((Real.log 3 / 2) * 1) = 1 / 2 := by simpa using tanh_half_log_three
  have hqm : 0 < avgQM (Real.log 3 / 2) 1 2 δ θ := by rw [avgQM_def, ht]; nlinarith
  have hc : 0 < θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) := by
    linarith [c_sym_pos hδ0 (by linarith) hθ0,
      show θ + (1 - 2 * θ) * (δ + δ - 2 * δ * δ) = θ + 2 * δ * (1 - δ) * (1 - 2 * θ) by ring]
  have hqt : avgQT (Real.log 3 / 2) 1 δ δ θ < 0 := by rw [avgQT_def, ht]; nlinarith
  have hw : 0 < avgW (Real.log 3 / 2) 1 2 δ δ θ := by rw [avgW_def, ht]; linarith
  exact ⟨Real.log 3 / 2, 1, 2, δ, θ, hδ0, by linarith, hθ0.le, hθ1.le,
    div_pos (Real.log_pos (by norm_num)) (by norm_num), by norm_num, by norm_num,
    hδhalf, hθ1, hqm, hqt, hw, hP ht⟩

/-- Both skewness orderings (`skew(W) < skew(Q_M)` and `skew(Q_M) < skew(W)`) occur inside the
strict symmetric heat-engine regime (Fig. 2(a)–(b)). -/
theorem exists_skewness_both_orders_in_heat_engine :
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2)) ∧
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2)) := by
  refine ⟨log3_he_witness (1 / 10) (1 / 5) (fun _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_,
    log3_he_witness (1 / 4) (7 / 10) (fun _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_⟩
  · rw [cumulant_pathWork_three, cumulant_pathWork_two, cumulant_pathHeatM_three,
      cumulant_pathHeatM_two, cum3W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
      cum3QM_def, varQM_def, ht]; norm_num
    exact (div_neg_of_neg_of_pos (by norm_num) (by positivity)).trans
      (div_pos (by norm_num) (by positivity))
  · rw [cumulant_pathWork_three, cumulant_pathWork_two, cumulant_pathHeatM_three,
      cumulant_pathHeatM_two, cum3W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
      cum3QM_def, varQM_def, ht]; norm_num
    have hpW := rpow32_pos (show (0 : ℝ) < 3111 / 400 by norm_num)
    have hpQ := rpow32_pos (show (0 : ℝ) < 1071 / 100 by norm_num)
    have hsq_lt : ((28413 : ℝ) / 4000 * ((1071 : ℝ) / 100) ^ ((3 : ℝ) / 2)) ^ 2 <
        ((5817 : ℝ) / 500 * ((3111 : ℝ) / 400) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, rpow32_sq (by norm_num), rpow32_sq (by norm_num)]; norm_num
    rw [div_lt_div_iff₀ hpQ hpW]; nlinarith

/-- Both kurtosis orderings (`kurt(W) < kurt(Q_M)` and `kurt(Q_M) < kurt(W)`) occur inside the
strict symmetric heat-engine regime (Fig. 2(c)–(d)). -/
theorem exists_kurtosis_both_orders_in_heat_engine :
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 <
        cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2) ∧
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 <
        cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2) := by
  refine ⟨log3_he_witness (1 / 10) (1 / 5) (fun _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 <
        cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_,
    log3_he_witness (1 / 10) (1 / 4) (fun _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 <
        cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_⟩ <;>
  · rw [cumulant_pathWork_four, cumulant_pathWork_two, cumulant_pathHeatM_four,
      cumulant_pathHeatM_two, cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def,
      varW_def, cum4QM_def, varQM_def, ht]; norm_num

/-- Third-cumulant ratio violates both the lower bound `symEta^3` and the upper bound `1`
inside the strict symmetric heat-engine regime (Fig. 3). -/
theorem exists_ratio_three_violates_lower_and_upper :
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      (0 : ℝ) < symEta ν₁ ν₂ δ θ ^ 3) ∧
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ) := by
  refine ⟨log3_he_witness (1 / 10) (1 / 5) (fun _ ν₁ ν₂ δ θ μ ↦
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      (0 : ℝ) < symEta ν₁ ν₂ δ θ ^ 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_,
    log3_he_witness (1 / 10) (7 / 20) (fun _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 3 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_⟩
  · exact ⟨by rw [cumulant_pathHeatM_three, cum3QM_def, ht]; norm_num,
      by rw [cumulant_pathWork_three, cumulant_pathHeatM_three, cum3W_def, moment3W_def,
        moment2W_def, avgW_def, cum3QM_def, ht]; norm_num,
      by rw [symEta_def]; norm_num⟩
  · exact ⟨by rw [cumulant_pathHeatM_three, cum3QM_def, ht]; norm_num,
      by rw [cumulant_pathWork_three, cumulant_pathHeatM_three, cum3W_def, moment3W_def,
        moment2W_def, avgW_def, cum3QM_def, ht]; norm_num⟩

/-- Fourth-cumulant ratio violates both the lower bound `symEta^4` and the upper bound `1`
inside the strict symmetric heat-engine regime (Fig. 3). -/
theorem exists_ratio_four_violates_lower_and_upper :
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEta ν₁ ν₂ δ θ ^ 4) ∧
    (∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ) := by
  refine ⟨log3_he_witness (1 / 10) (1 / 3) (fun _ ν₁ ν₂ δ θ μ ↦
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEta ν₁ ν₂ δ θ ^ 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_,
    log3_he_witness (1 / 10) (3 / 10) (fun _ ν₁ ν₂ _ _ μ ↦
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      1 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ ?_⟩
  · exact ⟨by rw [cumulant_pathHeatM_four, cum4QM_def, ht]; norm_num,
      by rw [cumulant_pathWork_four, cumulant_pathHeatM_four, cum4W_def, moment4W_def,
        moment3W_def, moment2W_def, avgW_def, cum4QM_def, ht]; norm_num,
      by rw [symEta_def]; norm_num⟩
  · exact ⟨by rw [cumulant_pathHeatM_four, cum4QM_def, ht]; norm_num,
      by rw [cumulant_pathWork_four, cumulant_pathHeatM_four, cum4W_def, moment4W_def,
        moment3W_def, moment2W_def, avgW_def, cum4QM_def, ht]; norm_num⟩

/-- Counterexample in the strict symmetric heat-engine regime where `κ₃(Q_M) < 0` and
`skew(Q_M) < skew(W)`, yet `κ₃(W) / κ₃(Q_M) < (κ₂(W) / κ₂(Q_M))^(3/2)`. -/
theorem erratum_eq576_cum3_lower_counterexample :
    ∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ <
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) := by
  have hw := log3_he_witness (1 / 4) (7 / 10) (fun _ ν₁ ν₂ _ θ μ ↦
      0 < θ ∧ cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ <
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ by
    refine ⟨by norm_num, by rw [cumulant_pathHeatM_three, cum3QM_def, ht]; norm_num, ?_, ?_⟩
    · rw [cumulant_pathWork_three, cumulant_pathWork_two, cumulant_pathHeatM_three,
        cumulant_pathHeatM_two, cum3W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
        cum3QM_def, varQM_def, ht]; norm_num
      have hpW := rpow32_pos (show (0 : ℝ) < 3111 / 400 by norm_num)
      have hpQ := rpow32_pos (show (0 : ℝ) < 1071 / 100 by norm_num)
      have hsq_lt : ((28413 : ℝ) / 4000 * ((1071 : ℝ) / 100) ^ ((3 : ℝ) / 2)) ^ 2 <
          ((5817 : ℝ) / 500 * ((3111 : ℝ) / 400) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, rpow32_sq (by norm_num), rpow32_sq (by norm_num)]; norm_num
      rw [div_lt_div_iff₀ hpQ hpW]; nlinarith
    · rw [cumulant_pathWork_three, cumulant_pathHeatM_three, cumulant_pathWork_two,
        cumulant_pathHeatM_two, cum3W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
        cum3QM_def, varQM_def, ht]; norm_num
      have hsq : ((1353 : ℝ) / 2216) ^ 2 < ((61 / 84 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [rpow32_sq (by norm_num)]; norm_num
      have hp := rpow32_pos (show (0 : ℝ) < 61 / 84 by norm_num)
      nlinarith
  rcases hw with ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, hθ0, hθ1, hβ, hν₁, hν, hδ, hθ,
    hQM, hQT, hW, hθpos, h1, h2, h3⟩
  exact ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, hθ0, hθ1, hβ, hν₁, hν, hδ, hθpos, hθ,
    hQM, hQT, hW, h1, h2, h3⟩

/-- Counterexample in the strict symmetric heat-engine regime where `κ₃(Q_M) < 0` and
`skew(W) < skew(Q_M)`, yet `(κ₂(W) / κ₂(Q_M))^(3/2) < κ₃(W) / κ₃(Q_M)`. -/
theorem erratum_eq580_cum3_upper_counterexample :
    ∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) ∧
      (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ := by
  have hw := log3_he_witness (1 / 20) (1 / 2) (fun _ ν₁ ν₂ _ θ μ ↦
      0 < θ ∧ cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ ((3 : ℝ) / 2) <
        cumulant (pathHeatM ν₂) 3 μ / cumulant (pathHeatM ν₂) 2 μ ^ ((3 : ℝ) / 2) ∧
      (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ ((3 : ℝ) / 2) <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦ by
    refine ⟨by norm_num, by rw [cumulant_pathHeatM_three, cum3QM_def, ht]; norm_num, ?_, ?_⟩
    · rw [cumulant_pathWork_three, cumulant_pathWork_two, cumulant_pathHeatM_three,
        cumulant_pathHeatM_two, cum3W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
        cum3QM_def, varQM_def, ht]; norm_num
      have hpW := rpow32_pos (show (0 : ℝ) < 66 / 25 by norm_num)
      have hpQ := rpow32_pos (show (0 : ℝ) < 719 / 100 by norm_num)
      have hsq_lt : ((2871 : ℝ) / 500 * ((66 : ℝ) / 25) ^ ((3 : ℝ) / 2)) ^ 2 <
          ((219 : ℝ) / 125 * ((719 : ℝ) / 100) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, rpow32_sq (by norm_num), rpow32_sq (by norm_num)]; norm_num
      rw [div_lt_div_iff₀ hpW hpQ]; nlinarith
    · rw [cumulant_pathWork_two, cumulant_pathHeatM_two, cumulant_pathWork_three,
        cumulant_pathHeatM_three, cum3W_def, moment3W_def, moment2W_def, avgW_def, varW_def,
        cum3QM_def, varQM_def, ht]; norm_num
      have hsq : ((264 / 719 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < ((292 : ℝ) / 957) ^ 2 := by
        rw [rpow32_sq (by norm_num)]; norm_num
      have hp := (rpow32_pos (show (0 : ℝ) < 264 / 719 by norm_num)).le
      nlinarith
  rcases hw with ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, hθ0, hθ1, hβ, hν₁, hν, hδ, hθ,
    hQM, hQT, hW, hθpos, h1, h2, h3⟩
  exact ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, hθ0, hθ1, hβ, hν₁, hν, hδ, hθpos, hθ,
    hQM, hQT, hW, h1, h2, h3⟩

/-- Counterexample in the strict symmetric heat-engine regime where `κ₄(Q_M) < 0` and
`kurt(Q_M) < kurt(W)`, yet `κ₄(W) / κ₄(Q_M) < symEta^4` and `< (κ₂(W) / κ₂(Q_M))^2`. -/
theorem erratum_eq582_cum4_lower_counterexample :
    ∃ β ν₁ ν₂ δ θ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ θ 1 hδ0 hδ1 hδ0 hδ1 hθ0 hθ1 (by linarith) (by linarith)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ < 1 ∧
      0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 <
        cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < symEta ν₁ ν₂ δ θ ^ 4 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ <
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2 := by
  have hw := log3_he_witness (1 / 20) (1 / 2) (fun _ ν₁ ν₂ δ θ μ ↦
      0 < θ ∧ cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      cumulant (pathHeatM ν₂) 4 μ / cumulant (pathHeatM ν₂) 2 μ ^ 2 <
        cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathWork ν₁ ν₂) 2 μ ^ 2 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < symEta ν₁ ν₂ δ θ ^ 4 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ <
        (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦
    ⟨by norm_num,
      by rw [cumulant_pathHeatM_four, cum4QM_def, ht]; norm_num,
      by rw [cumulant_pathWork_four, cumulant_pathWork_two, cumulant_pathHeatM_four,
        cumulant_pathHeatM_two, cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def,
        varW_def, cum4QM_def, varQM_def, ht]; norm_num,
      by rw [cumulant_pathWork_four, cumulant_pathHeatM_four, cum4W_def, moment4W_def,
        moment3W_def, moment2W_def, avgW_def, cum4QM_def, symEta_def, ht]; norm_num,
      by rw [cumulant_pathWork_four, cumulant_pathHeatM_four, cumulant_pathWork_two,
        cumulant_pathHeatM_two, cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def,
        varW_def, cum4QM_def, varQM_def, ht]; norm_num⟩
  rcases hw with ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, hθ0, hθ1, hβ, hν₁, hν, hδ, hθ,
    hQM, hQT, hW, hθpos, h1, h2, h3, h4⟩
  exact ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, hθ0, hθ1, hβ, hν₁, hν, hδ, hθpos, hθ,
    hQM, hQT, hW, h1, h2, h3, h4⟩

private lemma tanh_eq_exp_sub_div_add (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
  rw [h2x]; field_simp

private lemma tanh_quarter_bounds : 0 < Real.tanh (1 / 4 : ℝ) ∧ Real.tanh (1 / 4 : ℝ) < 1 / 4 := by
  rw [tanh_eq_exp_sub_div_add, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  set e := Real.exp (1 / 2 : ℝ)
  have he_pos : 0 < e := Real.exp_pos _
  have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr (by norm_num)
  have he_sq : e ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have he_lt : e < 5 / 3 := by nlinarith [Real.exp_one_lt_d9]
  exact ⟨div_pos (by linarith) (by linarith),
    (div_lt_iff₀ (by linarith : 0 < e + 1)).mpr (by linarith)⟩

private lemma tanh_half_bounds : 0 < Real.tanh (1 / 2 : ℝ) ∧ Real.tanh (1 / 2 : ℝ) < 1 / 2 := by
  rw [tanh_eq_exp_sub_div_add, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact ⟨div_pos (by linarith) (by linarith),
    (div_lt_iff₀ (by linarith : 0 < Real.exp 1 + 1)).mpr (by linarith)⟩

/-- Tighter-than-Otto fourth-cumulant efficiency bound in the strict symmetric heat-engine
regime at `θ = 7/10, ν₁ = 1, ν₂ = 2, β = 1/4, δ = 1/40`, where `κ₄(Q_M) < 0` and
`κ₃(Q_M) < 0` and `symEta^4 < κ₄(W)/κ₄(Q_M) < (1 - ν₁/ν₂)^4` while `(1 - ν₁/ν₂)^4` lies
strictly below `(κ₂(W)/κ₂(Q_M))^2` and `(κ₄(W)/κ₄(Q_M))^3 < (κ₃(W)/κ₃(Q_M))^4`. -/
theorem bof_panel_c_tighter_otto :
    let β : ℝ := 1 / 4
    let ν₁ : ℝ := 1
    let ν₂ : ℝ := 2
    let δ : ℝ := 1 / 40
    let θ : ℝ := 7 / 10
    let μ := pathMeasure β ν₁ δ δ θ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      cumulant (pathHeatM ν₂) 4 μ < 0 ∧ cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      symEta ν₁ ν₂ δ θ ^ 4 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < (1 - ν₁ / ν₂) ^ 4 ∧
      (1 - ν₁ / ν₂) ^ 4 < (cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ) ^ 2 ∧
      (cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ) ^ 3 <
        (cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ) ^ 4 := by
  intro β ν₁ ν₂ δ θ μ
  obtain ⟨ht0, ht1⟩ := tanh_quarter_bounds
  set t := Real.tanh (β * ν₁)
  have ht0' : 0 < t := by simpa [t, β, ν₁] using ht0
  have ht1' : t < 1 / 4 := by simpa [t, β, ν₁] using ht1
  have ht2 : t ^ 2 < 1 / 16 := by nlinarith
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hqm : 0 < avgQM β ν₁ ν₂ δ θ := by
    rw [avgQM_def]; dsimp only [β, ν₁, ν₂, δ, θ]; change 0 < _ * t; linarith
  have hqt : avgQT β ν₁ δ δ θ < 0 := by
    rw [avgQT_def]; dsimp only [β, ν₁, δ, θ]; change _ * t < 0; linarith
  have hw : 0 < avgW β ν₁ ν₂ δ δ θ := by
    rw [avgW_def]; dsimp only [β, ν₁, ν₂, δ, θ]; linarith
  have hk4Q_eq : cum4QM β ν₁ ν₂ δ θ =
      -7 * (134100309 * t ^ 4 - 222376000 * t ^ 2 + 88000000) / 3125000 := by
    rw [cum4QM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
  have hk4Q : cum4QM β ν₁ ν₂ δ θ < 0 := by rw [hk4Q_eq]; linarith
  have hk3Q_eq : cum3QM β ν₁ ν₂ δ θ = 133 * t * (17689 * t ^ 2 - 22000) / 62500 := by
    rw [cum3QM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
  have hk3Q : cum3QM β ν₁ ν₂ δ θ < 0 := by
    rw [hk3Q_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by norm_num)
  have hvQ_eq : varQM β ν₁ ν₂ δ θ = -7 * (2527 * t ^ 2 - 4000) / 2500 := by
    rw [varQM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
  have hvQ : 0 < varQM β ν₁ ν₂ δ θ := by rw [hvQ_eq]; linarith
  have hlo4 : symEta ν₁ ν₂ δ θ ^ 4 < cum4W β ν₁ ν₂ δ δ θ / cum4QM β ν₁ ν₂ δ θ := by
    have hdiff : cum4W β ν₁ ν₂ δ δ θ - symEta ν₁ ν₂ δ θ ^ 4 * cum4QM β ν₁ ν₂ δ θ =
        39 * (13254941144529 * t ^ 2 - 1054080054460) / 44700103000000 := by
      rw [cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def, cum4QM_def, symEta_def]
      dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    exact (lt_div_iff_of_neg hk4Q).mpr (by linarith)
  have hhi4 : cum4W β ν₁ ν₂ δ δ θ / cum4QM β ν₁ ν₂ δ θ < 1 / 16 := by
    have hdiff : 16 * cum4W β ν₁ ν₂ δ δ θ - cum4QM β ν₁ ν₂ δ θ =
        (845055225597 * t ^ 4 + 4381004492000 * t ^ 2 + 94714000000) / 31250000000 := by
      rw [cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def, cum4QM_def]
      dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    have hpos : 0 < 16 * cum4W β ν₁ ν₂ δ δ θ - cum4QM β ν₁ ν₂ δ θ := by
      rw [hdiff]; have : 0 ≤ t ^ 2 := sq_nonneg t; positivity
    exact (div_lt_iff_of_neg hk4Q).mpr (by linarith)
  have hlo2 : (1 / 16 : ℝ) < (varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ) ^ 2 := by
    have hdiff : 4 * varW β ν₁ ν₂ δ δ θ - varQM β ν₁ ν₂ δ θ =
        (81499 * t ^ 2 + 482000) / 250000 := by
      rw [varW_def, varQM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    have hpos : 0 < 4 * varW β ν₁ ν₂ δ δ θ - varQM β ν₁ ν₂ δ θ := by
      rw [hdiff]; have : 0 ≤ t ^ 2 := sq_nonneg t; positivity
    have hgt : (1 / 4 : ℝ) < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ :=
      (lt_div_iff₀ hvQ).mpr (by linarith)
    nlinarith
  have hlo3 : (1 / 8 : ℝ) < cum3W β ν₁ ν₂ δ δ θ / cum3QM β ν₁ ν₂ δ θ := by
    have hdiff : 8 * cum3W β ν₁ ν₂ δ δ θ - cum3QM β ν₁ ν₂ δ θ =
        -13 * t * (12361777 * t ^ 2 + 70229000) / 62500000 := by
      rw [cum3W_def, moment3W_def, moment2W_def, avgW_def, cum3QM_def]
      dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    have hneg : 8 * cum3W β ν₁ ν₂ δ δ θ - cum3QM β ν₁ ν₂ δ θ < 0 := by
      rw [hdiff]
      have : 0 ≤ t ^ 2 := sq_nonneg t
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity))
        (by norm_num)
    exact (lt_div_iff_of_neg hk3Q).mpr (by linarith)
  have hcmp : (cum4W β ν₁ ν₂ δ δ θ / cum4QM β ν₁ ν₂ δ θ) ^ 3 <
      (cum3W β ν₁ ν₂ δ δ θ / cum3QM β ν₁ ν₂ δ θ) ^ 4 := by
    have hpos4 : 0 < cum4W β ν₁ ν₂ δ δ θ / cum4QM β ν₁ ν₂ δ θ :=
      lt_trans (by rw [symEta_def]; dsimp only [ν₁, ν₂, δ, θ]; norm_num) hlo4
    have hp1 : (cum4W β ν₁ ν₂ δ δ θ / cum4QM β ν₁ ν₂ δ θ) ^ 3 < (1 / 16 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hhi4 hpos4.le (by norm_num)
    have hp2 : (1 / 8 : ℝ) ^ 4 < (cum3W β ν₁ ν₂ δ δ θ / cum3QM β ν₁ ν₂ δ θ) ^ 4 :=
      pow_lt_pow_left₀ hlo3 (by norm_num) (by norm_num)
    have heq : (1 / 16 : ℝ) ^ 3 = (1 / 8 : ℝ) ^ 4 := by norm_num
    linarith
  rw [cumulant_pathHeatM_four, cumulant_pathHeatM_three, cumulant_pathWork_four,
    cumulant_pathWork_two, cumulant_pathHeatM_two, cumulant_pathWork_three]
  refine ⟨hqm, hqt, hw, hk4Q, hk3Q, hlo4, ?_, ?_, hcmp⟩
  · convert hhi4 using 2; dsimp only [ν₁, ν₂]; norm_num
  · convert hlo2 using 2; dsimp only [ν₁, ν₂]; norm_num

/-- Tighter-than-Otto third-cumulant efficiency bound in the strict symmetric heat-engine
regime at `θ = 1/5, ν₁ = 1, ν₂ = 5/2, β = 1/2, δ = 1/10`, where `0 < κ₃(Q_M)`, `0 < κ₄(Q_M)`,
and `symEta^3 < κ₃(W)/κ₃(Q_M) < (1 - ν₁/ν₂)^3` while `(1 - ν₁/ν₂)^2 < κ₂(W)/κ₂(Q_M)` and
`(1 - ν₁/ν₂)^4 < κ₄(W)/κ₄(Q_M)`. -/
theorem bof_panel_d_tighter_otto :
    let β : ℝ := 1 / 2
    let ν₁ : ℝ := 1
    let ν₂ : ℝ := 5 / 2
    let δ : ℝ := 1 / 10
    let θ : ℝ := 1 / 5
    let μ := pathMeasure β ν₁ δ δ θ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 < avgQM β ν₁ ν₂ δ θ ∧ avgQT β ν₁ δ δ θ < 0 ∧ 0 < avgW β ν₁ ν₂ δ δ θ ∧
      0 < cumulant (pathHeatM ν₂) 3 μ ∧ 0 < cumulant (pathHeatM ν₂) 4 μ ∧
      symEta ν₁ ν₂ δ θ ^ 3 < cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < (1 - ν₁ / ν₂) ^ 3 ∧
      (1 - ν₁ / ν₂) ^ 2 < cumulant (pathWork ν₁ ν₂) 2 μ / cumulant (pathHeatM ν₂) 2 μ ∧
      (1 - ν₁ / ν₂) ^ 4 < cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ := by
  intro β ν₁ ν₂ δ θ μ
  obtain ⟨ht0, ht1⟩ := tanh_half_bounds
  set t := Real.tanh (β * ν₁)
  have ht0' : 0 < t := by simpa [t, β, ν₁] using ht0
  have ht1' : t < 1 / 2 := by simpa [t, β, ν₁] using ht1
  have ht2 : t ^ 2 < 1 / 4 := by nlinarith
  have ht4 : t ^ 4 < 1 / 16 := by nlinarith [sq_nonneg t]
  have hqm : 0 < avgQM β ν₁ ν₂ δ θ := by
    rw [avgQM_def]; dsimp only [β, ν₁, ν₂, δ, θ]; change 0 < _ * t; linarith
  have hqt : avgQT β ν₁ δ δ θ < 0 := by
    rw [avgQT_def]; dsimp only [β, ν₁, δ, θ]; change _ * t < 0; linarith
  have hw : 0 < avgW β ν₁ ν₂ δ δ θ := by
    rw [avgW_def]; dsimp only [β, ν₁, ν₂, δ, θ]; linarith
  have hk3Q_eq : cum3QM β ν₁ ν₂ δ θ = 8 * t * (16 * t ^ 2 + 125) / 125 := by
    rw [cum3QM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
  have hk3Q : 0 < cum3QM β ν₁ ν₂ δ θ := by rw [hk3Q_eq]; positivity
  have hk4Q_eq : cum4QM β ν₁ ν₂ δ θ = -2 * (768 * t ^ 4 + 8000 * t ^ 2 - 15625) / 625 := by
    rw [cum4QM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
  have hk4Q : 0 < cum4QM β ν₁ ν₂ δ θ := by rw [hk4Q_eq]; linarith
  have hvQ_eq : varQM β ν₁ ν₂ δ θ = -(16 * t ^ 2 - 125) / 25 := by
    rw [varQM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
  have hvQ : 0 < varQM β ν₁ ν₂ δ θ := by rw [hvQ_eq]; linarith
  have hlo3 : symEta ν₁ ν₂ δ θ ^ 3 < cum3W β ν₁ ν₂ δ δ θ / cum3QM β ν₁ ν₂ δ θ := by
    have hdiff : cum3W β ν₁ ν₂ δ δ θ - symEta ν₁ ν₂ δ θ ^ 3 * cum3QM β ν₁ ν₂ δ θ =
        153 * t / 200 := by
      rw [cum3W_def, moment3W_def, moment2W_def, avgW_def, cum3QM_def, symEta_def]
      dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    exact (lt_div_iff₀ hk3Q).mpr (by linarith)
  have hhi3 : cum3W β ν₁ ν₂ δ δ θ / cum3QM β ν₁ ν₂ δ θ < 27 / 125 := by
    have hdiff : 125 * cum3W β ν₁ ν₂ δ δ θ - 27 * cum3QM β ν₁ ν₂ δ θ =
        -2 * t * (203833 * t ^ 2 + 845375) / 15625 := by
      rw [cum3W_def, moment3W_def, moment2W_def, avgW_def, cum3QM_def]
      dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    have hneg : 125 * cum3W β ν₁ ν₂ δ δ θ - 27 * cum3QM β ν₁ ν₂ δ θ < 0 := by
      rw [hdiff]
      have : 0 ≤ t ^ 2 := sq_nonneg t
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity))
        (by norm_num)
    exact (div_lt_iff₀ hk3Q).mpr (by linarith)
  have hlo2 : (9 / 25 : ℝ) < varW β ν₁ ν₂ δ δ θ / varQM β ν₁ ν₂ δ θ := by
    have hdiff : 25 * varW β ν₁ ν₂ δ δ θ - 9 * varQM β ν₁ ν₂ δ θ =
        (3071 * t ^ 2 + 19250) / 625 := by
      rw [varW_def, varQM_def]; dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    have hpos : 0 < 25 * varW β ν₁ ν₂ δ δ θ - 9 * varQM β ν₁ ν₂ δ θ := by
      rw [hdiff]; have : 0 ≤ t ^ 2 := sq_nonneg t; positivity
    exact (lt_div_iff₀ hvQ).mpr (by linarith)
  have hlo4 : (81 / 625 : ℝ) < cum4W β ν₁ ν₂ δ δ θ / cum4QM β ν₁ ν₂ δ θ := by
    have hdiff : 625 * cum4W β ν₁ ν₂ δ δ θ - 81 * cum4QM β ν₁ ν₂ δ θ =
        2 * (38040477 * t ^ 4 + 327524500 * t ^ 2 + 1058218750) / 390625 := by
      rw [cum4W_def, moment4W_def, moment3W_def, moment2W_def, avgW_def, cum4QM_def]
      dsimp only [β, ν₁, ν₂, δ, θ, t]; ring
    have hpos : 0 < 625 * cum4W β ν₁ ν₂ δ δ θ - 81 * cum4QM β ν₁ ν₂ δ θ := by
      rw [hdiff]
      have : 0 ≤ t ^ 2 := sq_nonneg t
      have : 0 ≤ t ^ 4 := pow_nonneg ht0'.le 4
      positivity
    exact (lt_div_iff₀ hk4Q).mpr (by linarith)
  rw [cumulant_pathHeatM_three, cumulant_pathHeatM_four, cumulant_pathWork_three,
    cumulant_pathWork_two, cumulant_pathHeatM_two, cumulant_pathWork_four]
  refine ⟨hqm, hqt, hw, hk3Q, hk4Q, hlo3, ?_, ?_, ?_⟩
  · convert hhi3 using 2; dsimp only [ν₁, ν₂]; norm_num
  · convert hlo2 using 2; dsimp only [ν₁, ν₂]; norm_num
  · convert hlo4 using 2; dsimp only [ν₁, ν₂]; norm_num

/-- At `θ = 1/2` in the strict symmetric heat-engine regime (`0 < δ < 1/2`, `0 < β`, `0 < ν₁`,
`0 < avgW`), `κ₃(Q_M) < 0` and the third-cumulant ratio ALWAYS satisfies
`symEta^3 < κ₃(W) / κ₃(Q_M) < 1`. -/
theorem cum3_ratio_bounds_at_half {β ν₁ ν₂ δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hβ : 0 < β) (hν₁ : 0 < ν₁) (hW : 0 < avgW β ν₁ ν₂ δ δ (1 / 2)) :
    let μ := pathMeasure β ν₁ δ δ (1 / 2) 1 hδ0.le (by linarith) hδ0.le (by linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cumulant (pathHeatM ν₂) 3 μ < 0 ∧
      symEta ν₁ ν₂ δ (1 / 2) ^ 3 <
        cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ ∧
      cumulant (pathWork ν₁ ν₂) 3 μ / cumulant (pathHeatM ν₂) 3 μ < 1 := by
  intro μ
  have ht0 := tanh_pos (mul_pos hβ hν₁)
  have ht_sq := tanh_sq_lt_one (β * ν₁)
  set t := Real.tanh (β * ν₁)
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hν₂ : 0 < ν₂ := by
    have hW' := hW; rw [avgW_def] at hW'
    have hmul : 0 < (1 - 2 * δ) * ν₂ - ν₁ := by
      have : 2 * ((1 - 2 * δ) * (1 / 2) * ν₂ -
          (1 / 2 + (1 - 2 * (1 / 2)) * (δ + δ - 2 * δ * δ)) * ν₁) * t =
          ((1 - 2 * δ) * ν₂ - ν₁) * t := by ring
      rw [this] at hW'
      exact pos_of_mul_pos_left hW' ht0.le
    nlinarith
  have h1dt : 0 < 1 - (1 - 2 * δ) ^ 2 * t ^ 2 := by
    have hsq_le : (1 - 2 * δ) ^ 2 ≤ 1 := by nlinarith
    have := mul_le_of_le_one_left (sq_nonneg t) hsq_le
    linarith
  have hc3Q_eq : cum3QM β ν₁ ν₂ δ (1 / 2) =
      -(2 * (1 - 2 * δ) * ν₂ ^ 3 * t * (1 - (1 - 2 * δ) ^ 2 * t ^ 2)) := by
    rw [cum3QM_def]; dsimp only [t]; ring
  have hc3Q_neg : cum3QM β ν₁ ν₂ δ (1 / 2) < 0 := by
    rw [hc3Q_eq]; exact neg_lt_zero.mpr (by positivity)
  set Q := (ν₁ - 3 / 2 * (1 - 2 * δ) * ν₂) ^ 2 + 3 / 4 * (1 - 2 * δ) ^ 2 * ν₂ ^ 2
  have hQ : 0 < Q := by
    have h1 : 0 ≤ (ν₁ - 3 / 2 * (1 - 2 * δ) * ν₂) ^ 2 := sq_nonneg _
    have h2 : 0 < 3 / 4 * (1 - 2 * δ) ^ 2 * ν₂ ^ 2 := by positivity
    dsimp only [Q]; linarith
  have hlo_eq : cum3W β ν₁ ν₂ δ δ (1 / 2) -
      symEta ν₁ ν₂ δ (1 / 2) ^ 3 * cum3QM β ν₁ ν₂ δ (1 / 2) =
      -(8 * δ * (1 - δ) * ν₁ * t * Q / (1 - 2 * δ) ^ 2) := by
    rw [cum3W_def, moment3W_def, moment2W_def, avgW_def, symEta_def, cum3QM_def]
    dsimp only [Q, t]
    have hν₂ne : ν₂ ≠ 0 := hν₂.ne'
    have h12δne : 1 - 2 * δ ≠ 0 := h12δ.ne'
    field_simp; ring
  have hlo : symEta ν₁ ν₂ δ (1 / 2) ^ 3 <
      cum3W β ν₁ ν₂ δ δ (1 / 2) / cum3QM β ν₁ ν₂ δ (1 / 2) := by
    have h1δ : 0 < 1 - δ := by linarith
    have hnum : 0 < 8 * δ * (1 - δ) * ν₁ * t * Q / (1 - 2 * δ) ^ 2 := by positivity
    have hlt : cum3W β ν₁ ν₂ δ δ (1 / 2) <
        symEta ν₁ ν₂ δ (1 / 2) ^ 3 * cum3QM β ν₁ ν₂ δ (1 / 2) := by linarith
    exact (lt_div_iff_of_neg hc3Q_neg).mpr hlt
  have hhi_eq : cum3QM β ν₁ ν₂ δ (1 / 2) - cum3W β ν₁ ν₂ δ δ (1 / 2) =
      -(2 * ν₁ * t * (1 - t ^ 2) * Q) := by
    rw [cum3QM_def, cum3W_def, moment3W_def, moment2W_def, avgW_def]
    dsimp only [Q, t]; ring
  have hhi : cum3W β ν₁ ν₂ δ δ (1 / 2) / cum3QM β ν₁ ν₂ δ (1 / 2) < 1 := by
    have h1t : 0 < 1 - t ^ 2 := sub_pos.mpr ht_sq
    have hnum : 0 < 2 * ν₁ * t * (1 - t ^ 2) * Q := by positivity
    have hlt : cum3QM β ν₁ ν₂ δ (1 / 2) < cum3W β ν₁ ν₂ δ δ (1 / 2) := by linarith
    exact (div_lt_iff_of_neg hc3Q_neg).mpr (by linarith)
  rw [cumulant_pathHeatM_three, cumulant_pathWork_three]
  exact ⟨hc3Q_neg, hlo, hhi⟩

/-- Witness in the strict symmetric heat-engine regime at `θ = 1/2` where `κ₄(Q_M) ≠ 0` and
`κ₄(W) / κ₄(Q_M) < 0 < symEta^4`. -/
theorem exists_mohanta_half_cum4_neg :
    ∃ β ν₁ ν₂ δ : ℝ, ∃ hδ0 : 0 ≤ δ, ∃ hδ1 : δ ≤ 1,
      let μ := pathMeasure β ν₁ δ δ (1 / 2) 1 hδ0 hδ1 hδ0 hδ1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ δ < 1 / 2 ∧
      0 < avgQM β ν₁ ν₂ δ (1 / 2) ∧ avgQT β ν₁ δ δ (1 / 2) < 0 ∧
      0 < avgW β ν₁ ν₂ δ δ (1 / 2) ∧
      cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEta ν₁ ν₂ δ (1 / 2) ^ 4 := by
  have hw := log3_he_witness (1 / 10) (1 / 2) (fun _ ν₁ ν₂ δ θ μ ↦
      θ = 1 / 2 ∧ cumulant (pathHeatM ν₂) 4 μ ≠ 0 ∧
      cumulant (pathWork ν₁ ν₂) 4 μ / cumulant (pathHeatM ν₂) 4 μ < 0 ∧
      (0 : ℝ) < symEta ν₁ ν₂ δ θ ^ 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun ht ↦
    ⟨rfl,
      by rw [cumulant_pathHeatM_four, cum4QM_def, ht]; norm_num,
      by rw [cumulant_pathWork_four, cumulant_pathHeatM_four, cum4W_def, moment4W_def,
        moment3W_def, moment2W_def, avgW_def, cum4QM_def, ht]; norm_num,
      by rw [symEta_def]; norm_num⟩
  rcases hw with ⟨β, ν₁, ν₂, δ, θ, hδ0, hδ1, _, _, hβ, hν₁, hν, hδ, _,
    hQM, hQT, hW, rfl, h1, h2, h3⟩
  exact ⟨β, ν₁, ν₂, δ, hδ0, hδ1, hβ, hν₁, hν, hδ, hQM, hQT, hW, h1, h2, h3⟩

end Papers.arxiv_2305_10285
