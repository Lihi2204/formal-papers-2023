module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Probability.Moments.Variance

/-!
# Universal Lower Bounds for the Bias–Variance Trade-Off (`arXiv:2303.11706`)

Formalization of Section 2 (lines 294–331) of Alexis Derumigny and Johannes Schmidt-Hieber,
*Lower bounds for the trade-off between bias and mean absolute deviation*,
Statistics & Probability Letters 213 (2024), 110182 (`arXiv:2303.11706`).

Using the canonical squared Hellinger distance `InformationTheory.sqHellingerDist` and Hellinger
distance `hellingerDist P Q = √(InformationTheory.sqHellingerDist P Q)` over general measurable
spaces, we establish the abstract two-point variance lower bound relating `(E_P[X] - E_Q[X])^2` and
`H(P, Q)` to `Var[X; P] + Var[X; Q]`, specialize it to parametric statistical models and worst-case
variance bounds under a uniform bias constraint, and verify sharpness on a symmetric two-point
Bernoulli witness.

## Main declarations

* `hellingerDist`, `hellingerDist_def`, `hellingerDist_nonneg`, `hellingerDist_le_one`,
  `hellingerDist_sq`, `hellingerDist_self`, `hellingerDist_comm`: Hellinger distance `H(P, Q)`
  derived from canonical `InformationTheory.sqHellingerDist`.
* `sq_integral_sub_div_mul_inv_sub_le_variance_add`: universal change-of-measure variance lower
  bound in terms of Hellinger distance.
* `model_sq_integral_sub_le_variance_add`, `model_worstCase_variance_lower_bound`,
  `model_worstCase_sSup_variance_lower_bound`: specialization to statistical models and worst-case
  variance lower bounds in `ℝ≥0∞` and `ℝ`.
* `bernoulli_sq_integral_sub_div_mul_inv_sub_eq_variance_add`: exact attainment witness on `Bool`.

## Source correspondence

* `main_StatsAndProbLetters.tex` (Section 2, lines 294–331):
  * Squared Hellinger distance $H(P, Q)^2 = \frac{1}{2} \int (\sqrt{p} - \sqrt{q})^2 \, d\nu$
    (lines 301–302): `InformationTheory.sqHellingerDist`, `hellingerDist`,
    `InformationTheory.sqHellingerDist_eq_half_integral_of_ac`.
  * `\label{lem.general_lb}`, eq. `\eqref{eq.lem1_2}` (lines 303–311):
    `sq_integral_sub_div_mul_inv_sub_le_variance_add`.
  * Eq. `\eqref{eq.1}` (lines 313–319): `model_sq_integral_sub_le_variance_add`.
  * Worst-case variance lower bound (lines 320–326): `model_worstCase_variance_lower_bound`,
    `model_worstCase_sSup_variance_lower_bound`.
  * Sharpness witness on `Bool`: `bernoulli_sq_integral_sub_div_mul_inv_sub_eq_variance_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11706

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Hellinger distance from canonical squared Hellinger distance -/

section Hellinger

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Hellinger distance `H(P, Q) = √(sqHellingerDist P Q)` between measures `P` and `Q`. -/
noncomputable def hellingerDist (P Q : Measure Ω) : ℝ :=
  Real.sqrt (sqHellingerDist P Q)

/-- Definitional unfolding of `hellingerDist`. -/
theorem hellingerDist_def (P Q : Measure Ω) :
    hellingerDist P Q = Real.sqrt (sqHellingerDist P Q) := by rfl

/-- Nonnegativity of `hellingerDist`. -/
theorem hellingerDist_nonneg (P Q : Measure Ω) : 0 ≤ hellingerDist P Q :=
  Real.sqrt_nonneg _

/-- For probability measures `P` and `Q`, `hellingerDist P Q ≤ 1`. -/
theorem hellingerDist_le_one (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : hellingerDist P Q ≤ 1 := by
  rw [hellingerDist_def]
  exact Real.sqrt_le_one.mpr (sqHellingerDist_le_one P Q)

/-- Squaring `hellingerDist` recovers `InformationTheory.sqHellingerDist`. -/
@[simp, grind =]
theorem hellingerDist_sq (P Q : Measure Ω) :
    hellingerDist P Q ^ 2 = sqHellingerDist P Q := by
  rw [hellingerDist_def, Real.sq_sqrt (sqHellingerDist_nonneg P Q)]

/-- The Hellinger distance from any measure `P` to itself vanishes. -/
@[simp, grind =]
theorem hellingerDist_self (P : Measure Ω) : hellingerDist P P = 0 := by
  simp [hellingerDist_def]

/-- Symmetry of the Hellinger distance. -/
theorem hellingerDist_comm (P Q : Measure Ω) :
    hellingerDist P Q = hellingerDist Q P := by
  rw [hellingerDist_def, hellingerDist_def, sqHellingerDist_comm]

end Hellinger

/-! ### General change-of-measure variance lower bound -/

section GeneralLowerBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq (ρ : Measure Ω) {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) ρ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) ρ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) ρ) :
    (∫ ω, f ω * g ω ∂ρ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂ρ) * (∫ ω, g ω ^ 2 ∂ρ) := by
  set A := ∫ ω, f ω ^ 2 ∂ρ
  set B := ∫ ω, g ω ^ 2 ∂ρ
  set C := ∫ ω, f ω * g ω ∂ρ
  rcases (integral_nonneg fun _ ↦ sq_nonneg (g _)).eq_or_lt with hB_eq | hB_pos
  · have hg_ae : (fun ω ↦ g ω ^ 2) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp hB_eq.symm
    have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[ρ] 0 :=
      hg_ae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω]
    have hC0 : C = 0 := by dsimp [C]; rw [integral_congr_ae hfg_ae]; simp
    dsimp [B]; rw [hC0, ← hB_eq]; simp
  · have hquad_nonneg : 0 ≤ B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
      have hquad_eq : (fun ω ↦ (B * f ω - C * g ω) ^ 2) =
          fun ω ↦ B ^ 2 * f ω ^ 2 - 2 * B * C * (f ω * g ω) + C ^ 2 * g ω ^ 2 := by
        ext ω; ring
      calc 0 ≤ ∫ ω, (B * f ω - C * g ω) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
        _ = B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
          rw [hquad_eq, integral_add ?_ (hg2.const_mul (C ^ 2)),
            integral_sub (hf2.const_mul (B ^ 2)) (hfg.const_mul (2 * B * C)),
            integral_const_mul, integral_const_mul, integral_const_mul]
          exact (hf2.const_mul (B ^ 2)).sub (hfg.const_mul (2 * B * C))
    have hsub : 0 ≤ A * B - C ^ 2 := nonneg_of_mul_nonneg_right (by linarith) hB_pos
    linarith

private lemma rnDeriv_add_rnDeriv_eq_one_ae (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ᵐ ω ∂(P + Q),
      (P.rnDeriv (P + Q) ω).toReal + (Q.rnDeriv (P + Q) ω).toReal = 1 := by
  let ν := P + Q
  filter_upwards [Measure.rnDeriv_add' P Q ν, Measure.rnDeriv_self ν,
    Measure.rnDeriv_ne_top P ν, Measure.rnDeriv_ne_top Q ν] with ω hadd hself hPtop hQtop
  have hsum : P.rnDeriv ν ω + Q.rnDeriv ν ω = 1 := by
    have h := hadd.symm.trans hself
    simpa [Pi.add_apply, Pi.one_apply] using h
  rw [← ENNReal.toReal_add hPtop hQtop, hsum, ENNReal.toReal_one]

/-- For probability measures `P` and `Q` and a square-integrable real random variable `X` under
both `P` and `Q`, the squared difference of expectations is bounded in terms of the Hellinger
distance `hellingerDist P Q` and `Var[X; P] + Var[X; Q]`. -/
theorem sq_integral_sub_div_mul_inv_sub_le_variance_add
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : MemLp X 2 P) (hXQ : MemLp X 2 Q) :
    ((∫ ω, X ω ∂P - ∫ ω, X ω ∂Q) ^ 2 / (4 - 2 * sqHellingerDist P Q)) *
        ((hellingerDist P Q)⁻¹ - hellingerDist P Q) ^ 2 ≤
      Var[X; P] + Var[X; Q] := by
  by_cases hH0 : hellingerDist P Q = 0
  · simp [hH0, add_nonneg (variance_nonneg X P) (variance_nonneg X Q)]
  by_cases hH1 : hellingerDist P Q = 1
  · simp [hH1, add_nonneg (variance_nonneg X P) (variance_nonneg X Q)]
  have hH_pos : 0 < hellingerDist P Q :=
    lt_of_le_of_ne (hellingerDist_nonneg P Q) (Ne.symm hH0)
  have hH_lt_one : hellingerDist P Q < 1 :=
    lt_of_le_of_ne (hellingerDist_le_one P Q) hH1
  have hs_pos : 0 < sqHellingerDist P Q := by
    rw [← hellingerDist_sq P Q]
    exact sq_pos_of_pos hH_pos
  have hs_lt_one : sqHellingerDist P Q < 1 := by
    rw [← hellingerDist_sq P Q]
    nlinarith [hellingerDist_nonneg P Q]
  let ν : Measure Ω := P + Q
  let p : Ω → ℝ := fun ω ↦ (P.rnDeriv ν ω).toReal
  let q : Ω → ℝ := fun ω ↦ (Q.rnDeriv ν ω).toReal
  have hPν : P ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQν : Q ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' P
  let μP : ℝ := ∫ ω, X ω ∂P
  let μQ : ℝ := ∫ ω, X ω ∂Q
  let m : ℝ := (μP + μQ) / 2
  let Δ : ℝ := μP - μQ
  let Y : Ω → ℝ := fun ω ↦ X ω - m
  have hYP : MemLp Y 2 P := hXP.sub (memLp_const m)
  have hYQ : MemLp Y 2 Q := hXQ.sub (memLp_const m)
  have hYP1 : Integrable Y P := hYP.integrable one_le_two
  have hYQ1 : Integrable Y Q := hYQ.integrable one_le_two
  have hY2P : Integrable (fun ω ↦ Y ω ^ 2) P := hYP.integrable_sq
  have hY2Q : Integrable (fun ω ↦ Y ω ^ 2) Q := hYQ.integrable_sq
  have hY2ν : Integrable (fun ω ↦ Y ω ^ 2) ν := hY2P.add_measure hY2Q
  have hYP_mean : ∫ ω, Y ω ∂P = Δ / 2 := by
    rw [integral_sub (hXP.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    dsimp [Δ, m, μP, μQ]
    ring
  have hYQ_mean : ∫ ω, Y ω ∂Q = -(Δ / 2) := by
    rw [integral_sub (hXQ.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    dsimp [Δ, m, μP, μQ]
    ring
  have hvarP_eq : ∫ ω, Y ω ^ 2 ∂P = Var[X; P] + Δ ^ 2 / 4 := by
    have h1 := variance_eq_sub hYP
    rw [variance_sub_const hXP.aestronglyMeasurable m] at h1
    change Var[X; P] = (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 at h1
    rw [hYP_mean] at h1
    linarith
  have hvarQ_eq : ∫ ω, Y ω ^ 2 ∂Q = Var[X; Q] + Δ ^ 2 / 4 := by
    have h1 := variance_eq_sub hYQ
    rw [variance_sub_const hXQ.aestronglyMeasurable m] at h1
    change Var[X; Q] = (∫ ω, Y ω ^ 2 ∂Q) - (∫ ω, Y ω ∂Q) ^ 2 at h1
    rw [hYQ_mean] at h1
    linarith
  have hY2_sum : ∫ ω, Y ω ^ 2 ∂ν = Var[X; P] + Var[X; Q] + Δ ^ 2 / 2 := by
    rw [integral_add_measure hY2P hY2Q, hvarP_eq, hvarQ_eq]
    ring
  have hpY_int : Integrable (fun ω ↦ p ω * Y ω) ν :=
    (integrable_toReal_rnDeriv_mul_iff hPν).2 hYP1
  have hqY_int : Integrable (fun ω ↦ q ω * Y ω) ν :=
    (integrable_toReal_rnDeriv_mul_iff hQν).2 hYQ1
  have hYpq_int : Integrable (fun ω ↦ Y ω * (p ω - q ω)) ν := by
    have heq : (fun ω ↦ Y ω * (p ω - q ω)) = fun ω ↦ p ω * Y ω - q ω * Y ω := by
      ext ω; ring
    rw [heq]
    exact hpY_int.sub hqY_int
  have hΔ_eq : ∫ ω, Y ω * (p ω - q ω) ∂ν = Δ := by
    have heq : (fun ω ↦ Y ω * (p ω - q ω)) = fun ω ↦ p ω * Y ω - q ω * Y ω := by
      ext ω; ring
    rw [heq, integral_sub hpY_int hqY_int, integral_toReal_rnDeriv_mul hPν,
      integral_toReal_rnDeriv_mul hQν, hYP_mean, hYQ_mean]
    ring
  have hpq_sum : ∀ᵐ ω ∂ν, p ω + q ω = 1 := rnDeriv_add_rnDeriv_eq_one_ae P Q
  have hpq_sq_int : Integrable (fun ω ↦ (p ω - q ω) ^ 2) ν := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((Measure.measurable_rnDeriv P ν).ennreal_toReal.sub
        (Measure.measurable_rnDeriv Q ν).ennreal_toReal).pow_const 2 |>.aestronglyMeasurable
    · filter_upwards [hpq_sum] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hp0 : 0 ≤ p ω := ENNReal.toReal_nonneg
      have hq0 : 0 ≤ q ω := ENNReal.toReal_nonneg
      nlinarith
  have hCS1 : Δ ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂ν) * (∫ ω, (p ω - q ω) ^ 2 ∂ν) := by
    rw [← hΔ_eq]
    exact sq_integral_mul_le_integral_sq_mul_integral_sq ν hY2ν hpq_sq_int hYpq_int
  have hpq_mul_int : Integrable (fun ω ↦ p ω * q ω) ν := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((Measure.measurable_rnDeriv P ν).ennreal_toReal.mul
        (Measure.measurable_rnDeriv Q ν).ennreal_toReal).aestronglyMeasurable
    · filter_upwards [hpq_sum] with ω hω
      have hp0 : 0 ≤ p ω := ENNReal.toReal_nonneg
      have hq0 : 0 ≤ q ω := ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg (mul_nonneg hp0 hq0)]
      nlinarith
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (p ω * q ω)) ν := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((Measure.measurable_rnDeriv P ν).ennreal_toReal.mul
        (Measure.measurable_rnDeriv Q ν).ennreal_toReal).sqrt.aestronglyMeasurable
    · filter_upwards [hpq_sum] with ω hω
      have hp0 : 0 ≤ p ω := ENNReal.toReal_nonneg
      have hq0 : 0 ≤ q ω := ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by nlinarith)
  have hν_univ : ν.real Set.univ = 2 := by
    change (P + Q).real Set.univ = 2
    rw [measureReal_add_apply, probReal_univ, probReal_univ]
    norm_num
  have hCS2 : (hellingerAffinity P Q) ^ 2 ≤ 2 * ∫ ω, p ω * q ω ∂ν := by
    have haff : hellingerAffinity P Q =
        ∫ ω, Real.sqrt (p ω * q ω) * (1 : ℝ) ∂ν := by
      rw [hellingerAffinity_def]
      simp [p, q, ν]
    have h12 : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) ν := integrable_const _
    have hsqrt2_int : Integrable (fun ω ↦ Real.sqrt (p ω * q ω) ^ 2) ν :=
      hpq_mul_int.congr (ae_of_all _ fun ω ↦
        (Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).symm)
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq ν hsqrt2_int h12
      (by simpa using hsqrt_int)
    have h1_int : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂ν = 2 := by
      rw [integral_const, smul_eq_mul, one_pow, mul_one, hν_univ]
    have hsqrt_sq : ∫ ω, Real.sqrt (p ω * q ω) ^ 2 ∂ν = ∫ ω, p ω * q ω ∂ν :=
      integral_congr_ae (ae_of_all _ fun ω ↦
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    rw [← haff, h1_int, hsqrt_sq] at hcs
    linarith
  have hpq_sq_val : ∫ ω, (p ω - q ω) ^ 2 ∂ν = 2 - 4 * ∫ ω, p ω * q ω ∂ν := by
    have hae : (fun ω ↦ (p ω - q ω) ^ 2) =ᵐ[ν] fun ω ↦ 1 - 4 * (p ω * q ω) := by
      filter_upwards [hpq_sum] with ω hω
      nlinarith
    rw [integral_congr_ae hae, integral_sub (integrable_const _) (hpq_mul_int.const_mul 4),
      integral_const, integral_const_mul, smul_eq_mul, mul_one, hν_univ]
  have haff_eq : hellingerAffinity P Q = 1 - sqHellingerDist P Q := by
    rw [sqHellingerDist_def, ← hellingerSq_def,
      hellingerSq_eq_two_mul_one_sub_hellingerAffinity P Q]
    ring
  have hpq_sq_bound :
      ∫ ω, (p ω - q ω) ^ 2 ∂ν ≤
        hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q) := by
    rw [hpq_sq_val, hellingerDist_sq]
    nlinarith [hCS2, haff_eq]
  have hY2_nonneg : 0 ≤ ∫ ω, Y ω ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have h_main :
      Δ ^ 2 ≤
        (Var[X; P] + Var[X; Q] + Δ ^ 2 / 2) *
          (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q)) := by
    calc Δ ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂ν) * (∫ ω, (p ω - q ω) ^ 2 ∂ν) := hCS1
      _ ≤ (∫ ω, Y ω ^ 2 ∂ν) * (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q)) :=
          mul_le_mul_of_nonneg_left hpq_sq_bound hY2_nonneg
      _ = (Var[X; P] + Var[X; Q] + Δ ^ 2 / 2) *
            (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q)) := by
          rw [hY2_sum]
  have hden_pos : 0 < 4 - 2 * sqHellingerDist P Q := by linarith
  have hfac_pos : 0 < hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q) :=
    mul_pos (sq_pos_of_pos hH_pos) hden_pos
  have h_alg :
      ((Δ ^ 2 / (4 - 2 * sqHellingerDist P Q)) *
          ((hellingerDist P Q)⁻¹ - hellingerDist P Q) ^ 2) *
          (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q)) =
        Δ ^ 2 - (Δ ^ 2 / 2) * (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q)) := by
    have hs_eq : sqHellingerDist P Q = hellingerDist P Q ^ 2 := (hellingerDist_sq P Q).symm
    rw [hs_eq] at hden_pos ⊢
    field_simp [hH_pos.ne', hden_pos.ne']
    ring
  refine le_of_mul_le_mul_right ?_ hfac_pos
  change ((Δ ^ 2 / (4 - 2 * sqHellingerDist P Q)) *
      ((hellingerDist P Q)⁻¹ - hellingerDist P Q) ^ 2) *
      (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q)) ≤
    (Var[X; P] + Var[X; Q]) * (hellingerDist P Q ^ 2 * (4 - 2 * sqHellingerDist P Q))
  rw [h_alg]
  linarith

end GeneralLowerBound

/-! ### Statistical model specialization and worst-case variance bounds -/

section ModelLowerBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Parametric model specialization of the universal change-of-measure variance lower bound
for a family of probability measures `P : ℝ → Measure Ω` and estimator `θhat : Ω → ℝ`. -/
theorem model_sq_integral_sub_le_variance_add
    (P : ℝ → Measure Ω) (θ θ' : ℝ)
    [IsProbabilityMeasure (P θ)] [IsProbabilityMeasure (P θ')]
    {θhat : Ω → ℝ} (hθ : MemLp θhat 2 (P θ)) (hθ' : MemLp θhat 2 (P θ')) :
    ((∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ') ^ 2 /
        (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
        ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2 ≤
      Var[θhat; P θ] + Var[θhat; P θ'] :=
  sq_integral_sub_div_mul_inv_sub_le_variance_add hθ hθ'

private lemma model_quarter_sq_sub_le_variance_add
    {Θ : Set ℝ} {P : ℝ → Measure Ω} (hP : ∀ η ∈ Θ, IsProbabilityMeasure (P η))
    {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    {θhat : Ω → ℝ} (hmem : ∀ η ∈ Θ, MemLp θhat 2 (P η))
    {B : ℝ} (hB : ∀ η ∈ Θ, |η - ∫ ω, θhat ω ∂P η| ≤ B) (hsep : 4 * B ≤ |θ - θ'|) :
    (((1 / 4 : ℝ) * (θ - θ') ^ 2) / (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
        ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2 ≤
      Var[θhat; P θ] + Var[θhat; P θ'] := by
  have hPθ : IsProbabilityMeasure (P θ) := hP θ hθ
  have hPθ' : IsProbabilityMeasure (P θ') := hP θ' hθ'
  have hbase := model_sq_integral_sub_le_variance_add P θ θ' (hmem θ hθ) (hmem θ' hθ')
  have hbias_diff :
      |θ - θ'| - B - B ≤ |∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ'| := by
    have hid :
        θ - θ' = (θ - ∫ ω, θhat ω ∂P θ) - (θ' - ∫ ω, θhat ω ∂P θ') +
          (∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ') := by ring
    have htri1 : |θ - θ'| ≤
        |(θ - ∫ ω, θhat ω ∂P θ) - (θ' - ∫ ω, θhat ω ∂P θ')| +
          |∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ'| := by
      conv_lhs => rw [hid]
      exact abs_add_le _ _
    have htri2 : |(θ - ∫ ω, θhat ω ∂P θ) - (θ' - ∫ ω, θhat ω ∂P θ')| ≤
        |θ - ∫ ω, θhat ω ∂P θ| + |θ' - ∫ ω, θhat ω ∂P θ'| :=
      abs_sub _ _
    linarith [hB θ hθ, hB θ' hθ']
  have hhalf : (1 / 2 : ℝ) * |θ - θ'| ≤ |∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ'| := by
    linarith
  have hsq : (1 / 4 : ℝ) * (θ - θ') ^ 2 ≤ (∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ') ^ 2 := by
    have hpow : ((1 / 2 : ℝ) * |θ - θ'|) ^ 2 ≤ |∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ'| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _)) hhalf 2
    rw [mul_pow, sq_abs, sq_abs] at hpow
    linarith
  have hden : 0 < 4 - 2 * sqHellingerDist (P θ) (P θ') := by
    linarith [sqHellingerDist_le_one (P θ) (P θ')]
  have hstep :
      (((1 / 4 : ℝ) * (θ - θ') ^ 2) / (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
          ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2 ≤
        ((∫ ω, θhat ω ∂P θ - ∫ ω, θhat ω ∂P θ') ^ 2 /
            (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
          ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2 := by
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq hden.le) (sq_nonneg _)
  exact hstep.trans hbase

/-- **Worst-case variance lower bound** (in `ℝ≥0∞`): for a statistical model `(P η : η ∈ Θ)`
and any estimator `θhat` with uniform bias bounded by `B`, any pair `θ, θ' ∈ Θ` with
`4 * B ≤ |θ - θ'|` yields a lower bound on `2 * ⨆ η ∈ Θ, ENNReal.ofReal (Var[θhat; P η])`. -/
theorem model_worstCase_variance_lower_bound
    {Θ : Set ℝ} {P : ℝ → Measure Ω} (hP : ∀ η ∈ Θ, IsProbabilityMeasure (P η))
    {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    {θhat : Ω → ℝ} (hmem : ∀ η ∈ Θ, MemLp θhat 2 (P η))
    {B : ℝ} (hB : ∀ η ∈ Θ, |η - ∫ ω, θhat ω ∂P η| ≤ B) (hsep : 4 * B ≤ |θ - θ'|) :
    ENNReal.ofReal
        ((((1 / 4 : ℝ) * (θ - θ') ^ 2) / (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
          ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2) ≤
      2 * ⨆ η ∈ Θ, ENNReal.ofReal (Var[θhat; P η]) := by
  have hle := model_quarter_sq_sub_le_variance_add hP hθ hθ' hmem hB hsep
  have hofReal :
      ENNReal.ofReal
          ((((1 / 4 : ℝ) * (θ - θ') ^ 2) / (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
            ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2) ≤
        ENNReal.ofReal (Var[θhat; P θ] + Var[θhat; P θ']) :=
    ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_add (variance_nonneg θhat (P θ)) (variance_nonneg θhat (P θ'))] at hofReal
  have h1 : ENNReal.ofReal (Var[θhat; P θ]) ≤ ⨆ η ∈ Θ, ENNReal.ofReal (Var[θhat; P η]) :=
    le_biSup (fun η ↦ ENNReal.ofReal (Var[θhat; P η])) hθ
  have h2 : ENNReal.ofReal (Var[θhat; P θ']) ≤ ⨆ η ∈ Θ, ENNReal.ofReal (Var[θhat; P η]) :=
    le_biSup (fun η ↦ ENNReal.ofReal (Var[θhat; P η])) hθ'
  exact hofReal.trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

/-- **Worst-case variance lower bound** (real `sSup` corollary): under the same bias bound and
separation `4 * B ≤ |θ - θ'|`, if the variance family is bounded above on `Θ`, then the
Hellinger lower bound is at most `2 * sSup ((fun η ↦ Var[θhat; P η]) '' Θ)`. -/
theorem model_worstCase_sSup_variance_lower_bound
    {Θ : Set ℝ} {P : ℝ → Measure Ω} (hP : ∀ η ∈ Θ, IsProbabilityMeasure (P η))
    {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    {θhat : Ω → ℝ} (hmem : ∀ η ∈ Θ, MemLp θhat 2 (P η))
    {B : ℝ} (hB : ∀ η ∈ Θ, |η - ∫ ω, θhat ω ∂P η| ≤ B) (hsep : 4 * B ≤ |θ - θ'|)
    (hbdd : BddAbove ((fun η ↦ Var[θhat; P η]) '' Θ)) :
    (((1 / 4 : ℝ) * (θ - θ') ^ 2) / (4 - 2 * sqHellingerDist (P θ) (P θ'))) *
        ((hellingerDist (P θ) (P θ'))⁻¹ - hellingerDist (P θ) (P θ')) ^ 2 ≤
      2 * sSup ((fun η ↦ Var[θhat; P η]) '' Θ) := by
  have hle := model_quarter_sq_sub_le_variance_add hP hθ hθ' hmem hB hsep
  have h1 : Var[θhat; P θ] ≤ sSup ((fun η ↦ Var[θhat; P η]) '' Θ) :=
    le_csSup hbdd ⟨θ, hθ, rfl⟩
  have h2 : Var[θhat; P θ'] ≤ sSup ((fun η ↦ Var[θhat; P η]) '' Θ) :=
    le_csSup hbdd ⟨θ', hθ', rfl⟩
  linarith

end ModelLowerBounds

/-! ### Sharpness witness on `Bool` -/

section SharpnessWitness

/-- Sharpness witness on `Bool`: for `P = Ber(true, false, 1/4)`, `Q = Ber(true, false, 3/4)`,
and `X b = if b then 1 else -1`, the Hellinger distance lies strictly in `(0, 1)`, `X` is
square-integrable under both measures, and equality holds in the universal variance lower bound. -/
theorem bernoulli_sq_integral_sub_div_mul_inv_sub_eq_variance_add
    {P Q : Measure Bool} {X : Bool → ℝ}
    (hP : P = bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩)
    (hQ : Q = bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩)
    (hX : X = fun b ↦ if b then 1 else -1) :
    MemLp X 2 P ∧ MemLp X 2 Q ∧
      0 < hellingerDist P Q ∧ hellingerDist P Q < 1 ∧
      ((∫ ω, X ω ∂P - ∫ ω, X ω ∂Q) ^ 2 / (4 - 2 * sqHellingerDist P Q)) *
          ((hellingerDist P Q)⁻¹ - hellingerDist P Q) ^ 2 =
        Var[X; P] + Var[X; Q] := by
  subst hP hQ hX
  set p0 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  set q0 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  set P : Measure Bool := bernoulliMeasure true false p0
  set Q : Measure Bool := bernoulliMeasure true false q0
  set X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hXP : MemLp X 2 P :=
    (memLp_two_iff_integrable_sq
      (integrable_bernoulliMeasure true false p0 X).aestronglyMeasurable).2
      (integrable_bernoulliMeasure true false p0 (fun b ↦ X b ^ 2))
  have hXQ : MemLp X 2 Q :=
    (memLp_two_iff_integrable_sq
      (integrable_bernoulliMeasure true false q0 X).aestronglyMeasurable).2
      (integrable_bernoulliMeasure true false q0 (fun b ↦ X b ^ 2))
  have hEP : ∫ ω, X ω ∂P = -(1 / 2 : ℝ) := by
    rw [integral_bernoulliMeasure]
    simp [p0, X]
    norm_num
  have hEQ : ∫ ω, X ω ∂Q = (1 / 2 : ℝ) := by
    rw [integral_bernoulliMeasure]
    simp [q0, X]
    norm_num
  have hVarP : Var[X; P] = 3 / 4 := by
    rw [variance_eq_sub hXP, hEP]
    change (∫ ω, X ω ^ 2 ∂P) - (-(1 / 2 : ℝ)) ^ 2 = 3 / 4
    rw [integral_bernoulliMeasure]
    simp [p0, X]
    norm_num
  have hVarQ : Var[X; Q] = 3 / 4 := by
    rw [variance_eq_sub hXQ, hEQ]
    change (∫ ω, X ω ^ 2 ∂Q) - (1 / 2 : ℝ) ^ 2 = 3 / 4
    rw [integral_bernoulliMeasure]
    simp [q0, X]
    norm_num
  have hPt : P {true} = ENNReal.ofReal (1 / 4) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p0 (measurableSet_singleton true) rfl (by simp),
      ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
    norm_num [p0]
  have hPf : P {false} = ENNReal.ofReal (3 / 4) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p0 (measurableSet_singleton false) (by simp) rfl,
      ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
    simp [p0, unitInterval.symm]
    norm_num
  have hQt : Q {true} = ENNReal.ofReal (3 / 4) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem q0 (measurableSet_singleton true) rfl (by simp),
      ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
    norm_num [q0]
  have hQf : Q {false} = ENNReal.ofReal (1 / 4) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem q0 (measurableSet_singleton false) (by simp) rfl,
      ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
    simp [q0, unitInterval.symm]
    norm_num
  have haff_e : ehellingerAffinity P Q = ENNReal.ofReal (Real.sqrt 3 / 2) := by
    rw [ehellingerAffinity_def,
      hellingerIntegral_fintype P (by norm_num) (by norm_num),
      Fintype.sum_bool, hPt, hPf, hQt, hQf]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    congr 1
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
    have h316 : Real.sqrt (1 / 4 * (3 / 4)) = Real.sqrt 3 / 4 := by
      rw [show (1 / 4 * (3 / 4) : ℝ) = 3 * (1 / 4) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    have h316' : Real.sqrt (3 / 4 * (1 / 4)) = Real.sqrt 3 / 4 := by
      rw [mul_comm (3 / 4 : ℝ) (1 / 4), h316]
    rw [h316, h316']
    ring
  have haff : hellingerAffinity P Q = Real.sqrt 3 / 2 := by
    have h := ehellingerAffinity_eq_ofReal_hellingerAffinity (μ := P) (ν := Q)
    rw [haff_e] at h
    have hpos : 0 ≤ Real.sqrt 3 / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    exact (ENNReal.ofReal_eq_ofReal_iff
      (hellingerAffinity_nonneg P Q) hpos).mp h.symm
  have hs_val : sqHellingerDist P Q = 1 - Real.sqrt 3 / 2 := by
    rw [sqHellingerDist_def, ← hellingerSq_def,
      hellingerSq_eq_two_mul_one_sub_hellingerAffinity P Q, haff]
    ring
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs_pos : 0 < sqHellingerDist P Q := by linarith
  have hs_lt : sqHellingerDist P Q < 1 := by linarith
  have hH_pos : 0 < hellingerDist P Q := by
    rw [hellingerDist_def]
    exact Real.sqrt_pos.mpr hs_pos
  have hH_lt : hellingerDist P Q < 1 := by
    rw [hellingerDist_def, Real.sqrt_lt' (by norm_num)]
    linarith
  refine ⟨hXP, hXQ, hH_pos, hH_lt, ?_⟩
  rw [hEP, hEQ, hVarP, hVarQ]
  have hH_sq : hellingerDist P Q ^ 2 = sqHellingerDist P Q := hellingerDist_sq P Q
  have hinv :
      ((hellingerDist P Q)⁻¹ - hellingerDist P Q) ^ 2 =
        (1 - sqHellingerDist P Q) ^ 2 / sqHellingerDist P Q := by
    rw [← hH_sq]
    field_simp [hH_pos.ne']
  rw [hinv]
  have h_prod :
      (4 - 2 * sqHellingerDist P Q) * sqHellingerDist P Q = 1 / 2 := by
    rw [hs_val]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h_num : (1 - sqHellingerDist P Q) ^ 2 = 3 / 4 := by
    rw [hs_val]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc ((-(1 / 2 : ℝ) - 1 / 2) ^ 2 / (4 - 2 * sqHellingerDist P Q)) *
        ((1 - sqHellingerDist P Q) ^ 2 / sqHellingerDist P Q)
      = ((1 : ℝ) * (1 - sqHellingerDist P Q) ^ 2) /
          ((4 - 2 * sqHellingerDist P Q) * sqHellingerDist P Q) := by
        rw [div_mul_div_comm]
        congr 1
        norm_num
    _ = (3 / 4) / (1 / 2) := by rw [one_mul, h_num, h_prod]
    _ = 3 / 4 + 3 / 4 := by norm_num

end SharpnessWitness

end Papers.arxiv_2303_11706
