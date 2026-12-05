module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Nikolaos Pappas, Tony Q. S.
   Quek, Martin Haenggi, "Analysis of the Age of Information in Age-Threshold Slotted ALOHA",
   arXiv:2306.09787 (v1), https://arxiv.org/abs/2306.09787. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2306_09787.ConditionalSINR
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Beta Integrals, 2D Polar Coordinates, and Exact Planar Interference Integrals

Formalizes the spatial path-loss ratio `\delta = 2/\alpha`, the Euler reflection constant
`\Omega_\delta = \pi \delta / \sin(\pi \delta)`, the Appendix C radial Beta integral evaluations,
2D polar-coordinate and planar-to-radial substitution identities on `EuclideanSpace ℝ (Fin 2)`, and
the exact 2D planar integrals for natural-number order `m : ℕ`, log-attenuation integrability,
imaginary order `m = i\omega`, and negative order `m = -1` for Howard H. Yang, Nikolaos Pappas,
Tony Q. S. Quek, and Martin Haenggi, *Analysis of the Age of Information in Age-Threshold Slotted
ALOHA*, `arXiv:2306.09787v1`, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09787.pathLossRatio`, `Papers.arxiv_2306_09787.omegaDelta`,
  `Papers.arxiv_2306_09787.omegaDelta_eq_mul_Gamma`,
  `Papers.arxiv_2306_09787.integrableOn_radial_pow`,
  `Papers.arxiv_2306_09787.radial_beta_integral_eq_choose_mul_omegaDelta`.
- `Papers.arxiv_2306_09787.lintegral_radial_euclideanTwo`,
  `Papers.arxiv_2306_09787.integrable_radial_euclideanTwo_iff`,
  `Papers.arxiv_2306_09787.integral_radial_euclideanTwo`,
  `Papers.arxiv_2306_09787.lintegral_planar_comp_pow_div`,
  `Papers.arxiv_2306_09787.integrable_planar_comp_pow_div_iff`,
  `Papers.arxiv_2306_09787.integral_planar_comp_pow_div`.
- `Papers.arxiv_2306_09787.one_sub_one_sub_pow_eq_sum_Icc`,
  `Papers.arxiv_2306_09787.integrable_one_sub_interfererFactor_pow`,
  `Papers.arxiv_2306_09787.integral_one_sub_interfererFactor_pow`.
- `Papers.arxiv_2306_09787.lintegral_neg_log_interfererFactor_le`,
  `Papers.arxiv_2306_09787.lintegral_neg_log_interfererFactor_lt_top`,
  `Papers.arxiv_2306_09787.lintegral_neg_log_interfererFactor_lt_top_of_le_one`.
- `Papers.arxiv_2306_09787.norm_choose_I_mul_le`,
  `Papers.arxiv_2306_09787.abs_choose_sub_one_le_one`,
  `Papers.arxiv_2306_09787.norm_imagMoment_term_le`,
  `Papers.arxiv_2306_09787.summable_imagMoment_series`,
  `Papers.arxiv_2306_09787.integrable_one_sub_interfererFactor_cpow_I_mul`,
  `Papers.arxiv_2306_09787.integral_one_sub_interfererFactor_cpow_I_mul`.
- `Papers.arxiv_2306_09787.integrable_inv_interfererFactor_sub_one`,
  `Papers.arxiv_2306_09787.integral_inv_interfererFactor_sub_one`.

## Source correspondence

- `WiOpt.2023-v1.tex` (`arXiv:2306.09787v1`):
  - Section III-B, Eq. (13): `pathLossRatio`, `omegaDelta`, `omegaDelta_eq_mul_Gamma`.
  - Appendix C, Eqs. (43)–(45): `radial_beta_integral_eq_choose_mul_omegaDelta`,
    `one_sub_one_sub_pow_eq_sum_Icc`, `integral_one_sub_interfererFactor_pow`,
    `integral_one_sub_interfererFactor_cpow_I_mul`.
  - Section III-C, Theorem 2 (`m = -1` moment planar integral):
    `integrable_inv_interfererFactor_sub_one`, `integral_inv_interfererFactor_sub_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Path-Loss Ratio `\delta = 2/\alpha`, `\Omega_\delta`, and Radial Beta Integrals -/

/-- Path-loss exponent ratio `\delta = 2 / \alpha` in two spatial dimensions. -/
def pathLossRatio (α : ℝ) : ℝ :=
  2 / α

/-- Unfolding identity for `pathLossRatio`. -/
theorem pathLossRatio_def (α : ℝ) :
    pathLossRatio α = 2 / α := by rfl

/-- For positive path-loss exponent `\alpha > 0`, `\delta = 2 / \alpha > 0`. -/
theorem pathLossRatio_pos {α : ℝ} (hα : 0 < α) :
    0 < pathLossRatio α := by
  rw [pathLossRatio_def]
  positivity

/-- For path-loss exponent `\alpha > 2`, `\delta = 2 / \alpha < 1`. -/
theorem pathLossRatio_lt_one {α : ℝ} (hα : 2 < α) :
    pathLossRatio α < 1 := by
  rw [pathLossRatio_def, div_lt_one (by linarith)]
  exact hα

/-- Spatial interference reflection constant `\Omega_\delta = \frac{\pi \delta}{\sin(\pi \delta)}`.
-/
def omegaDelta (δ : ℝ) : ℝ :=
  Real.pi * δ / Real.sin (Real.pi * δ)

/-- Unfolding identity for `omegaDelta`. -/
theorem omegaDelta_def (δ : ℝ) :
    omegaDelta δ = Real.pi * δ / Real.sin (Real.pi * δ) := by rfl

/-- By Euler's reflection formula (`Real.Gamma_mul_Gamma_one_sub`),
`\Omega_\delta = \delta \, \Gamma(\delta) \, \Gamma(1 - \delta)`. -/
theorem omegaDelta_eq_mul_Gamma (δ : ℝ) :
    omegaDelta δ = δ * Real.Gamma δ * Real.Gamma (1 - δ) := by
  rw [omegaDelta_def, mul_assoc, Real.Gamma_mul_Gamma_one_sub]
  ring

/-- For `\delta \in (0, 1)`, `\Omega_\delta > 0`. -/
theorem omegaDelta_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < omegaDelta δ := by
  rw [omegaDelta_eq_mul_Gamma]
  have h1 : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ0
  have h2 : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private theorem rpow_chart_image_Ioi {δ : ℝ} (hδ0 : 0 < δ) :
    (fun w : ℝ ↦ w ^ δ) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext v
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact Real.rpow_pos_of_pos hw δ
  · intro hv
    refine ⟨v ^ δ⁻¹, Real.rpow_pos_of_pos hv δ⁻¹, ?_⟩
    rw [← Real.rpow_mul hv.le, inv_mul_cancel₀ hδ0.ne', Real.rpow_one]

private theorem rpow_chart_injOn_Ioi {δ : ℝ} (hδ0 : 0 < δ) :
    InjOn (fun w : ℝ ↦ w ^ δ) (Ioi (0 : ℝ)) := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have hw₁0 : 0 < w₁ := hw₁
  have hw₂0 : 0 < w₂ := hw₂
  have := congrArg (fun z : ℝ ↦ z ^ δ⁻¹) hEq
  simpa [← Real.rpow_mul hw₁0.le, ← Real.rpow_mul hw₂0.le, mul_inv_cancel₀ hδ0.ne'] using this

private theorem rpow_chart_hasDerivWithinAt (δ : ℝ) :
    ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun w : ℝ ↦ w ^ δ) (δ * w ^ (δ - 1)) (Ioi (0 : ℝ)) w :=
  fun _ hw ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hw))).hasDerivWithinAt

private theorem neg_one_pow_mul_beta_eq_choose_mul_omegaDelta {δ : ℝ} (hδ1 : δ < 1) (n : ℕ) :
    (-1 : ℝ) ^ (n + 2) * (δ * beta δ ((n : ℝ) + 1 - δ)) =
      Ring.choose (δ - 1) n * omegaDelta δ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_two, one_mul, Ring.choose_zero_right,
      ProbabilityTheory.beta, omegaDelta_eq_mul_Gamma]
    have hadd : δ + (1 - δ) = 1 := by ring
    rw [hadd, Real.Gamma_one, div_one]
    ring
  | succ m ih =>
    have hchoose : (m + 1 : ℝ) * Ring.choose (δ - 1) (m + 1) =
        (δ - 1 - (m : ℝ)) * Ring.choose (δ - 1) m := by
      have h2 := Ring.choose_smul_choose (δ - 1) (k := m) (n := m + 1) (Nat.le_succ m)
      have hsub : m + 1 - m = 1 := Nat.add_sub_cancel_left m 1
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, hsub, Ring.choose_one_right] at h2
      push_cast at h2
      linarith
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hchoose' : Ring.choose (δ - 1) (m + 1) =
        (δ - 1 - (m : ℝ)) / (m + 1 : ℝ) * Ring.choose (δ - 1) m := by
      rw [div_mul_eq_mul_div, eq_div_iff hm1, mul_comm]
      exact hchoose
    have hpos_m : 0 < (m : ℝ) + 1 - δ := by linarith
    have hpos_tot : 0 < (m : ℝ) + 1 := by positivity
    have hbeta : beta δ (((m + 1 : ℕ) : ℝ) + 1 - δ) =
        ((m : ℝ) + 1 - δ) / ((m : ℝ) + 1) * beta δ ((m : ℝ) + 1 - δ) := by
      simp only [ProbabilityTheory.beta, Nat.cast_add, Nat.cast_one]
      have harg1 : (m : ℝ) + 1 + 1 - δ = ((m : ℝ) + 1 - δ) + 1 := by ring
      have harg2 : δ + (((m : ℝ) + 1 - δ) + 1) = ((m : ℝ) + 1) + 1 := by ring
      have harg3 : δ + ((m : ℝ) + 1 - δ) = (m : ℝ) + 1 := by ring
      rw [harg1, harg2, harg3, Real.Gamma_add_one hpos_m.ne', Real.Gamma_add_one hpos_tot.ne',
        ← div_mul_div_comm]
      ring
    have hpow : (-1 : ℝ) ^ (m + 1 + 2) = -((-1 : ℝ) ^ (m + 2)) := by
      rw [pow_succ, mul_neg_one]
    rw [hpow, hbeta, hchoose']
    calc
      -((-1 : ℝ) ^ (m + 2)) * (δ * (((m : ℝ) + 1 - δ) / ((m : ℝ) + 1) *
          beta δ ((m : ℝ) + 1 - δ)))
        = -(((m : ℝ) + 1 - δ) / ((m : ℝ) + 1)) *
            ((-1 : ℝ) ^ (m + 2) * (δ * beta δ ((m : ℝ) + 1 - δ))) := by ring
      _ = -(((m : ℝ) + 1 - δ) / ((m : ℝ) + 1)) *
            (Ring.choose (δ - 1) m * omegaDelta δ) := by rw [ih]
      _ = (δ - 1 - (m : ℝ)) / ((m : ℝ) + 1) * Ring.choose (δ - 1) m * omegaDelta δ := by ring

/-- Integrability of `v \mapsto (1 + v^{\alpha/2})^{-k}` on `(0, \infty)` for `\alpha > 2` and
integer `k \ge 1`. -/
theorem integrableOn_radial_pow {α : ℝ} (hα : 2 < α) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun v : ℝ ↦ (1 + v ^ (α / 2)) ^ (-(k : ℝ))) (Ioi 0) volume := by
  set δ := pathLossRatio α
  have hα_pos : 0 < α := by linarith
  have hδ0 : 0 < δ := pathLossRatio_pos hα_pos
  have hδ1 : δ < 1 := pathLossRatio_lt_one hα
  have hα2 : α / 2 = δ⁻¹ := by simp only [δ, pathLossRatio_def, inv_div]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_add_of_le' hk
  rw [← rpow_chart_image_Ioi hδ0, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (rpow_chart_hasDerivWithinAt δ) (rpow_chart_injOn_Ioi hδ0)]
  have hbase : IntegrableOn
      (fun w : ℝ ↦ δ * (w ^ (δ - 1) * (1 + w) ^ (-(δ + ((n : ℝ) + 1 - δ)))))
      (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow hδ0 (by linarith)).const_mul δ
  refine hbase.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
  have hw0 : 0 < w := hw
  have hderiv_pos : 0 < δ * w ^ (δ - 1) := mul_pos hδ0 (Real.rpow_pos_of_pos hw0 (δ - 1))
  rw [smul_eq_mul, abs_of_pos hderiv_pos, hα2, ← Real.rpow_mul hw0.le,
    mul_inv_cancel₀ hδ0.ne', Real.rpow_one]
  have hexp : (-((n + 1 : ℕ) : ℝ)) = -(δ + ((n : ℝ) + 1 - δ)) := by push_cast; ring
  rw [hexp, mul_assoc]

private theorem integrableOn_radial_pow_one {α : ℝ} (hα : 2 < α) :
    IntegrableOn (fun v : ℝ ↦ (1 + v ^ (α / 2)) ^ (-(1 : ℝ))) (Ioi 0) volume := by
  have h := integrableOn_radial_pow hα (k := 1) le_rfl
  simpa only [Nat.cast_one] using h

/-- Radial Beta integral evaluation: for `\alpha > 2` and `k \ge 1`,
`(-1)^{k+1} \int_0^\infty (1 + v^{\alpha/2})^{-k} dv = \binom{\delta - 1}{k - 1} \Omega_\delta`.
-/
theorem radial_beta_integral_eq_choose_mul_omegaDelta {α : ℝ} (hα : 2 < α)
    {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k + 1) * (∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-(k : ℝ))) =
      Ring.choose (pathLossRatio α - 1) (k - 1) * omegaDelta (pathLossRatio α) := by
  set δ := pathLossRatio α
  have hα_pos : 0 < α := by linarith
  have hδ0 : 0 < δ := pathLossRatio_pos hα_pos
  have hδ1 : δ < 1 := pathLossRatio_lt_one hα
  have hα2 : α / 2 = δ⁻¹ := by simp only [δ, pathLossRatio_def, inv_div]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hint_eq : (∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ))) =
      δ * beta δ ((n : ℝ) + 1 - δ) := by
    rw [← rpow_chart_image_Ioi hδ0,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (rpow_chart_hasDerivWithinAt δ) (rpow_chart_injOn_Ioi hδ0)]
    have hcongr : ∀ w ∈ Ioi (0 : ℝ),
        |δ * w ^ (δ - 1)| • (1 + (w ^ δ) ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) =
          δ * (w ^ (δ - 1) * (1 + w) ^ (-(δ + ((n : ℝ) + 1 - δ)))) := by
      intro w hw
      have hw0 : 0 < w := hw
      have hderiv_pos : 0 < δ * w ^ (δ - 1) := mul_pos hδ0 (Real.rpow_pos_of_pos hw0 (δ - 1))
      rw [smul_eq_mul, abs_of_pos hderiv_pos, hα2, ← Real.rpow_mul hw0.le,
        mul_inv_cancel₀ hδ0.ne', Real.rpow_one]
      have hexp : (-((n + 1 : ℕ) : ℝ)) = -(δ + ((n : ℝ) + 1 - δ)) := by push_cast; ring
      rw [hexp, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      TauCeti.integral_rpow_mul_one_add_rpow hδ0 (by linarith)]
  rw [hint_eq]
  exact neg_one_pow_mul_beta_eq_choose_mul_omegaDelta hδ1 n

/-- Unsigned radial Beta integral identity:
`\int_0^\infty (1 + v^{\alpha/2})^{-(n+1)} dv = |\binom{\delta - 1}{n}| \Omega_\delta`. -/
theorem radial_beta_integral_eq_abs_choose_mul_omegaDelta {α : ℝ} (hα : 2 < α) (n : ℕ) :
    ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) =
      |Ring.choose (pathLossRatio α - 1) n| * omegaDelta (pathLossRatio α) := by
  have hδ0 : 0 < pathLossRatio α := pathLossRatio_pos (by linarith)
  have hδ1 : pathLossRatio α < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta (pathLossRatio α) := omegaDelta_pos hδ0 hδ1
  have hnn : 0 ≤ ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have h := congrArg abs (radial_beta_integral_eq_choose_mul_omegaDelta hα (Nat.succ_pos n))
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hnn, abs_of_pos hω] at h
  exact h

/-! ### 2. 2D Polar Coordinates and Planar-to-Radial Substitution -/

private theorem toSphere_univ_euclideanTwo :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_two 0 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]

private theorem volume_real_unitBall_euclideanTwo :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two 0 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal Real.pi_pos.le

/-- 2D polar-coordinate Lebesgue integral of a radial function on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lintegral_radial_euclideanTwo {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * g ρ := by
  have hf : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x‖) :=
    hg.comp continuous_norm.measurable
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf]
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)) *
            g ‖r • (u : EuclideanSpace ℝ (Fin 2))‖ =
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * g ρ := fun u ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
  simp_rw [hray, lintegral_const, toSphere_univ_euclideanTwo, mul_comm]

/-- Integrability of a radial function on `EuclideanSpace ℝ (Fin 2)` reduces to weighted
integrability on `(0, \infty)`. -/
theorem integrable_radial_euclideanTwo_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x‖) volume ↔
      IntegrableOn (fun ρ : ℝ ↦ ρ • g ρ) (Ioi 0) volume := by
  simpa only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one] using
    (MeasureTheory.integrable_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (f := g))

/-- 2D polar-coordinate Bochner integral of a radial function on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_radial_euclideanTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ =
      (2 * Real.pi) • ∫ ρ in Ioi (0 : ℝ), ρ • g ρ := by
  rw [MeasureTheory.integral_fun_norm_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) g,
    finrank_euclideanSpace_fin, volume_real_unitBall_euclideanTwo]
  simp only [Nat.reduceSub, pow_one, ← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]

private theorem sq_div_image_Ioi {c : ℝ} (hc : 0 < c) :
    (fun ρ : ℝ ↦ ρ ^ 2 / c) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext v
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    positivity
  · intro hv
    refine ⟨Real.sqrt (c * v), Real.sqrt_pos.mpr (mul_pos hc hv), ?_⟩
    rw [Real.sq_sqrt (mul_pos hc hv).le, mul_div_cancel_left₀ v hc.ne']

private theorem sq_div_injOn_Ioi {c : ℝ} (hc : 0 < c) :
    InjOn (fun ρ : ℝ ↦ ρ ^ 2 / c) (Ioi (0 : ℝ)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hEq
  have h1 : 0 < ρ₁ := hρ₁
  have h2 : 0 < ρ₂ := hρ₂
  have hsq : ρ₁ ^ 2 = ρ₂ ^ 2 := by
    have := congrArg (fun z ↦ z * c) hEq
    simpa [div_mul_cancel₀ _ hc.ne'] using this
  nlinarith

private theorem sq_div_hasDerivWithinAt (c : ℝ) :
    ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun ρ : ℝ ↦ ρ ^ 2 / c) (2 * ρ / c) (Ioi (0 : ℝ)) ρ := by
  intro ρ _
  have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) ((2 : ℕ) * ρ ^ (2 - 1)) ρ := hasDerivAt_pow 2 ρ
  simpa using (h1.div_const c).hasDerivWithinAt

private theorem sq_div_rpow_half_eq {θ r α ρ : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hα : 0 < α)
    (hρ : 0 < ρ) :
    (ρ ^ 2 / (r ^ 2 * θ ^ (pathLossRatio α))) ^ (α / 2) = ρ ^ α / (θ * r ^ α) := by
  have hc : 0 < r ^ 2 * θ ^ (pathLossRatio α) :=
    mul_pos (sq_pos_of_pos hr) (Real.rpow_pos_of_pos hθ _)
  rw [Real.div_rpow (sq_nonneg ρ) hc.le,
    Real.mul_rpow (sq_nonneg r) (Real.rpow_pos_of_pos hθ _).le,
    ← Real.rpow_natCast ρ 2, ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hρ.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hθ.le]
  have h2 : (2 : ℕ) * (α / 2) = α := by push_cast; ring
  have hδ : pathLossRatio α * (α / 2) = 1 := by
    rw [pathLossRatio_def]; field_simp [hα.ne']
  rw [h2, hδ, Real.rpow_one, mul_comm (r ^ α) θ]

/-- Planar-to-radial substitution (`v = \rho^2 / (r^2 \theta^\delta)`) for `ℝ≥0∞`-valued
measurable functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lintegral_planar_comp_pow_div {θ r α : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hα : 0 < α)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), h (‖x‖ ^ α / (θ * r ^ α)) =
      ENNReal.ofReal (Real.pi * r ^ 2 * θ ^ (pathLossRatio α)) *
        ∫⁻ v in Ioi (0 : ℝ), h (v ^ (α / 2)) := by
  set c : ℝ := r ^ 2 * θ ^ (pathLossRatio α)
  have hc : 0 < c := mul_pos (sq_pos_of_pos hr) (Real.rpow_pos_of_pos hθ _)
  have hg : Measurable (fun ρ : ℝ ↦ h (ρ ^ α / (θ * r ^ α))) :=
    hh.comp ((measurable_id.pow_const α).div_const _)
  rw [lintegral_radial_euclideanTwo hg]
  have hsub : ∫⁻ v in Ioi (0 : ℝ), h (v ^ (α / 2)) =
      ENNReal.ofReal (2 / c) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * h (ρ ^ α / (θ * r ^ α)) := by
    conv_lhs =>
      rw [← sq_div_image_Ioi hc,
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
          (sq_div_hasDerivWithinAt c) (sq_div_injOn_Ioi hc)]
    rw [← lintegral_const_mul' (ENNReal.ofReal (2 / c)) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ
    rw [abs_of_pos (by positivity), sq_div_rpow_half_eq hθ hr hα hρ0]
    have hmul : 2 * ρ / c = (2 / c) * ρ := by ring
    rw [hmul, ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hcalc : Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * (2 / c) = 2 * Real.pi := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hce : Real.pi * r ^ 2 * θ ^ (pathLossRatio α) = Real.pi * c := by simp only [c]; ring
    rw [hce]
    field_simp [hc_ne]
  exact hcalc.symm

/-- Planar-to-radial integrability equivalence (`v = \rho^2 / (r^2 \theta^\delta)`) for functions
valued in a normed space `E`. -/
theorem integrable_planar_comp_pow_div_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ r α : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hα : 0 < α) (h : ℝ → E) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ h (‖x‖ ^ α / (θ * r ^ α))) volume ↔
      IntegrableOn (fun v : ℝ ↦ h (v ^ (α / 2))) (Ioi 0) volume := by
  set c : ℝ := r ^ 2 * θ ^ (pathLossRatio α)
  have hc : 0 < c := mul_pos (sq_pos_of_pos hr) (Real.rpow_pos_of_pos hθ _)
  rw [integrable_radial_euclideanTwo_iff (g := fun ρ : ℝ ↦ h (ρ ^ α / (θ * r ^ α)))]
  have hsub : IntegrableOn (fun v : ℝ ↦ h (v ^ (α / 2))) (Ioi 0) volume ↔
      IntegrableOn (fun ρ : ℝ ↦ (2 / c) • (ρ • h (ρ ^ α / (θ * r ^ α)))) (Ioi 0) volume := by
    conv_lhs =>
      rw [← sq_div_image_Ioi hc, integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi (sq_div_hasDerivWithinAt c) (sq_div_injOn_Ioi hc)]
    refine integrableOn_congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioi
    have hρ0 : 0 < ρ := hρ
    rw [abs_of_pos (by positivity), sq_div_rpow_half_eq hθ hr hα hρ0, smul_smul]
    congr 1; ring
  rw [hsub]
  exact (integrable_smul_iff (by positivity : (2 / c : ℝ) ≠ 0)
    (f := fun ρ : ℝ ↦ ρ • h (ρ ^ α / (θ * r ^ α)))).symm

/-- Planar-to-radial Bochner integral substitution (`v = \rho^2 / (r^2 \theta^\delta)`) for
functions valued in a normed space `E`. -/
theorem integral_planar_comp_pow_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ r α : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hα : 0 < α) (h : ℝ → E) :
    ∫ x : EuclideanSpace ℝ (Fin 2), h (‖x‖ ^ α / (θ * r ^ α)) =
      (Real.pi * r ^ 2 * θ ^ (pathLossRatio α)) • ∫ v in Ioi (0 : ℝ), h (v ^ (α / 2)) := by
  set c : ℝ := r ^ 2 * θ ^ (pathLossRatio α)
  have hc : 0 < c := mul_pos (sq_pos_of_pos hr) (Real.rpow_pos_of_pos hθ _)
  rw [integral_radial_euclideanTwo (g := fun ρ : ℝ ↦ h (ρ ^ α / (θ * r ^ α)))]
  have hsub : ∫ v in Ioi (0 : ℝ), h (v ^ (α / 2)) =
      (2 / c) • ∫ ρ in Ioi (0 : ℝ), ρ • h (ρ ^ α / (θ * r ^ α)) := by
    conv_lhs =>
      rw [← sq_div_image_Ioi hc,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (sq_div_hasDerivWithinAt c) (sq_div_injOn_Ioi hc)]
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ
    rw [abs_of_pos (by positivity), sq_div_rpow_half_eq hθ hr hα hρ0, smul_smul]
    congr 1; ring
  rw [hsub, smul_smul]
  congr 1
  have hcalc : Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * (2 / c) = 2 * Real.pi := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hce : Real.pi * r ^ 2 * θ ^ (pathLossRatio α) = Real.pi * c := by simp only [c]; ring
    rw [hce]
    field_simp [hc_ne]
  exact hcalc.symm

/-! ### 3. Exact 2D Planar Integrals: Natural Order `m : ℕ`, Log-Attenuation, `i\omega`, and `-1` -/

/-- Exact binomial expansion `1 - (1 - z)^m = \sum_{k=1}^m \binom{m}{k} (-1)^{k+1} z^k`. -/
theorem one_sub_one_sub_pow_eq_sum_Icc (z : ℝ) (m : ℕ) :
    1 - (1 - z) ^ m = ∑ k ∈ Finset.Icc 1 m, (m.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * z ^ k := by
  have hbinom := add_pow (-z) (1 : ℝ) m
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  rw [hrange, Finset.sum_insert h0] at hbinom
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    at hbinom
  have h1 : (1 - z) ^ m = (-z + 1) ^ m := by ring
  rw [h1, hbinom]
  have hsum : (∑ x ∈ Finset.Icc 1 m, (-z) ^ x * (m.choose x : ℝ)) =
      -(∑ k ∈ Finset.Icc 1 m, (m.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * z ^ k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul z, mul_pow, pow_succ (-1 : ℝ)]
    ring
  linarith

private theorem div_one_add_pow_eq_rpow_neg {u : ℝ} (hu : 0 ≤ u) (a : ℝ) (k : ℕ) :
    (a / (1 + u)) ^ k = a ^ k * (1 + u) ^ (-(k : ℝ)) := by
  rw [div_pow, div_eq_mul_inv, Real.rpow_neg (by linarith), Real.rpow_natCast]

/-- Integrability of `x \mapsto 1 - (\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x)^m` on
`EuclideanSpace ℝ (Fin 2)` for `\alpha > 2`, `\theta > 0`, `r > 0`, and `m : ℕ`. -/
theorem integrable_one_sub_interfererFactor_pow {θ r α : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (a : ℝ) (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 - (interfererFactor θ r α a x) ^ m) volume := by
  have hα_pos : 0 < α := by linarith
  simp_rw [interfererFactor_def]
  rw [integrable_planar_comp_pow_div_iff hθ hr hα_pos (fun u : ℝ ↦ 1 - (1 - a / (1 + u)) ^ m)]
  have hsum : IntegrableOn (fun v : ℝ ↦ ∑ k ∈ Finset.Icc 1 m,
      ((m.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * a ^ k) * (1 + v ^ (α / 2)) ^ (-(k : ℝ)))
      (Ioi 0) volume :=
    integrable_finsetSum _ fun k hk ↦
      (integrableOn_radial_pow hα (Finset.mem_Icc.mp hk).1).const_mul _
  refine hsum.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  have hv0 : 0 < v := hv
  rw [one_sub_one_sub_pow_eq_sum_Icc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_one_add_pow_eq_rpow_neg (Real.rpow_pos_of_pos hv0 _).le]
  ring

/-- Exact 2D planar integral for natural-number order `m : ℕ`:
`\int_{\mathbb{R}^2} (1 - (\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x)^m)\,dx =
\pi r^2 \theta^\delta \Omega_\delta \sum_{k=1}^m \binom{m}{k}\binom{\delta-1}{k-1} a^k`. -/
theorem integral_one_sub_interfererFactor_pow {θ r α : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (a : ℝ) (m : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (1 - (interfererFactor θ r α a x) ^ m) =
      Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
        ∑ k ∈ Finset.Icc 1 m,
          (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) * a ^ k := by
  have hα_pos : 0 < α := by linarith
  simp_rw [interfererFactor_def]
  rw [integral_planar_comp_pow_div hθ hr hα_pos (fun u : ℝ ↦ 1 - (1 - a / (1 + u)) ^ m),
    smul_eq_mul]
  have hcongr : ∀ v ∈ Ioi (0 : ℝ),
      1 - (1 - a / (1 + v ^ (α / 2))) ^ m =
        ∑ k ∈ Finset.Icc 1 m,
          ((m.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * a ^ k) *
            (1 + v ^ (α / 2)) ^ (-(k : ℝ)) := by
    intro v hv
    have hv0 : 0 < v := hv
    rw [one_sub_one_sub_pow_eq_sum_Icc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_one_add_pow_eq_rpow_neg (Real.rpow_pos_of_pos hv0 _).le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finsetSum _ fun k hk ↦
      (integrableOn_radial_pow hα (Finset.mem_Icc.mp hk).1).const_mul _]
  have hsum : (∑ k ∈ Finset.Icc 1 m,
      ∫ v in Ioi (0 : ℝ), ((m.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * a ^ k) *
        (1 + v ^ (α / 2)) ^ (-(k : ℝ))) =
      omegaDelta (pathLossRatio α) * ∑ k ∈ Finset.Icc 1 m,
        (m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) * a ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul]
    have hbeta := radial_beta_integral_eq_choose_mul_omegaDelta hα (Finset.mem_Icc.mp hk).1
    calc
      (m.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * a ^ k *
          (∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-(k : ℝ)))
        = (m.choose k : ℝ) * a ^ k *
            ((-1 : ℝ) ^ (k + 1) * ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-(k : ℝ))) := by ring
      _ = (m.choose k : ℝ) * a ^ k *
            (Ring.choose (pathLossRatio α - 1) (k - 1) * omegaDelta (pathLossRatio α)) := by
          rw [hbeta]
      _ = omegaDelta (pathLossRatio α) *
            ((m.choose k : ℝ) * Ring.choose (pathLossRatio α - 1) (k - 1) * a ^ k) := by ring
  rw [hsum]
  ring

/-- Elementary log-attenuation bound: for `0 \le u \le a < 1`,
`-\log(1 - u) \le \frac{u}{1 - a}`. -/
theorem neg_log_one_sub_le_div {u a : ℝ} (hu0 : 0 ≤ u) (hua : u ≤ a) (ha1 : a < 1) :
    -Real.log (1 - u) ≤ u / (1 - a) := by
  have h1a : 0 < 1 - a := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hlog : -Real.log (1 - u) = Real.log (1 - u)⁻¹ := by rw [Real.log_inv]
  rw [hlog]
  calc
    Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    _ = u / (1 - u) := by field_simp [h1u.ne']; ring
    _ ≤ u / (1 - a) := div_le_div_of_nonneg_left hu0 h1a (by linarith)

/-- Explicit upper bound on the planar Lebesgue integral of the log-attenuation kernel:
`\int_{\mathbb{R}^2} (-\log(\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x))\,dx \le
\pi r^2 \theta^\delta \Omega_\delta \frac{a}{1 - a}`. -/
theorem lintegral_neg_log_interfererFactor_le {θ r α a : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (-Real.log (interfererFactor θ r α a x)) ≤
        ENNReal.ofReal (Real.pi * r ^ 2 * θ ^ (pathLossRatio α) *
          omegaDelta (pathLossRatio α) * (a / (1 - a))) := by
  have hα_pos : 0 < α := by linarith
  have hδ0 : 0 < pathLossRatio α := pathLossRatio_pos hα_pos
  have hδ1 : pathLossRatio α < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta (pathLossRatio α) := omegaDelta_pos hδ0 hδ1
  have h1a : 0 < 1 - a := by linarith
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (-Real.log (interfererFactor θ r α a x)) ≤
        ENNReal.ofReal ((a / (1 - a)) * (1 + ‖x‖ ^ α / (θ * r ^ α)) ^ (-(1 : ℝ))) := by
    intro x
    apply ENNReal.ofReal_le_ofReal
    rw [interfererFactor_def]
    have hden : 1 ≤ 1 + ‖x‖ ^ α / (θ * r ^ α) := by
      have : 0 ≤ ‖x‖ ^ α / (θ * r ^ α) :=
        div_nonneg (Real.rpow_nonneg (norm_nonneg x) α)
          (mul_pos hθ (Real.rpow_pos_of_pos hr α)).le
      linarith
    have hu0 : 0 ≤ a / (1 + ‖x‖ ^ α / (θ * r ^ α)) := div_nonneg ha0 (by linarith)
    have hua : a / (1 + ‖x‖ ^ α / (θ * r ^ α)) ≤ a := div_le_self ha0 hden
    calc
      -Real.log (1 - a / (1 + ‖x‖ ^ α / (θ * r ^ α)))
        ≤ (a / (1 + ‖x‖ ^ α / (θ * r ^ α))) / (1 - a) := neg_log_one_sub_le_div hu0 hua ha1
      _ = (a / (1 - a)) * (1 + ‖x‖ ^ α / (θ * r ^ α)) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (-Real.log (interfererFactor θ r α a x))
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal ((a / (1 - a)) * (1 + ‖x‖ ^ α / (θ * r ^ α)) ^ (-(1 : ℝ))) :=
        lintegral_mono hle
    _ = ENNReal.ofReal (Real.pi * r ^ 2 * θ ^ (pathLossRatio α)) *
          ∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal ((a / (1 - a)) * (1 + v ^ (α / 2)) ^ (-(1 : ℝ))) := by
        have hm : Measurable (fun u : ℝ ↦
            ENNReal.ofReal ((a / (1 - a)) * (1 + u) ^ (-(1 : ℝ)))) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.mul ((measurable_const.add measurable_id).pow_const _))
        exact lintegral_planar_comp_pow_div hθ hr hα_pos hm
    _ = ENNReal.ofReal (Real.pi * r ^ 2 * θ ^ (pathLossRatio α)) *
          ENNReal.ofReal (∫ v in Ioi (0 : ℝ), (a / (1 - a)) * (1 + v ^ (α / 2)) ^ (-(1 : ℝ))) := by
        congr 1
        have hint : IntegrableOn (fun v : ℝ ↦ (a / (1 - a)) * (1 + v ^ (α / 2)) ^ (-(1 : ℝ)))
            (Ioi 0) volume :=
          (integrableOn_radial_pow_one hα).const_mul (a / (1 - a))
        have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
            fun v : ℝ ↦ (a / (1 - a)) * (1 + v ^ (α / 2)) ^ (-(1 : ℝ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv0 : 0 < v := hv
          exact mul_nonneg (div_nonneg ha0 h1a.le) (Real.rpow_pos_of_pos (by positivity) _).le
        exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal (Real.pi * r ^ 2 * θ ^ (pathLossRatio α) *
          omegaDelta (pathLossRatio α) * (a / (1 - a))) := by
        rw [integral_const_mul]
        have h1 := radial_beta_integral_eq_choose_mul_omegaDelta hα (k := 1) le_rfl
        simp only [Nat.cast_one, Nat.reduceAdd, even_two, Even.neg_pow, one_pow, one_mul,
          Nat.sub_self, Ring.choose_zero_right] at h1
        rw [h1, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Finiteness of the planar Lebesgue integral of the log-attenuation kernel for `\alpha > 2`,
`\theta > 0`, `r > 0`, and `0 \le a < 1`. -/
theorem lintegral_neg_log_interfererFactor_lt_top {θ r α a : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (-Real.log (interfererFactor θ r α a x)) < ⊤ :=
  lt_of_le_of_lt (lintegral_neg_log_interfererFactor_le hα hθ hr ha0 ha1) ENNReal.ofReal_lt_top

/-- Finiteness of the planar Lebesgue integral of the log-attenuation kernel for `\alpha > 2`,
`\theta > 0`, `r > 0`, and `0 \le a \le 1`, including the `a = 1` boundary case. -/
theorem lintegral_neg_log_interfererFactor_lt_top_of_le_one {θ r α a : ℝ} (hα : 2 < α)
    (hθ : 0 < θ) (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (-Real.log (interfererFactor θ r α a x)) < ⊤ := by
  rcases eq_or_lt_of_le ha1 with rfl | ha1_lt
  · have hα_pos : 0 < α := by linarith
    have hm : Measurable (fun u : ℝ ↦ ENNReal.ofReal (-Real.log (1 - 1 / (1 + u)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_log.comp (measurable_const.sub (measurable_const.div
          (measurable_const.add measurable_id)))).neg
    have hsub :
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (-Real.log (interfererFactor θ r α 1 x)) =
          ENNReal.ofReal (Real.pi * r ^ 2 * θ ^ (pathLossRatio α)) *
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (-Real.log (1 - 1 / (1 + v ^ (α / 2)))) := by
      simp_rw [interfererFactor_def]
      exact lintegral_planar_comp_pow_div hθ hr hα_pos hm
    rw [hsub]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hrewrite :
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (-Real.log (1 - 1 / (1 + v ^ (α / 2)))) =
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv0 : 0 < v := hv
      have hu0 : 0 < v ^ (α / 2) := Real.rpow_pos_of_pos hv0 (α / 2)
      have hinv : (1 - 1 / (1 + v ^ (α / 2)))⁻¹ = 1 + v ^ (-(α / 2)) := by
        rw [Real.rpow_neg hv0.le]
        field_simp [hu0.ne', (show 1 + v ^ (α / 2) ≠ 0 by positivity)]
        ring
      rw [← Real.log_inv, hinv]
    rw [hrewrite]
    have hsplit :
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) =
          (∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2))))) +
            ∫⁻ v in Ici (1 : ℝ), ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) := by
      have h := lintegral_add_compl (μ := volume.restrict (Ioi (0 : ℝ)))
        (fun v : ℝ ↦ ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))))
        (s := Iio (1 : ℝ)) measurableSet_Iio
      have hs1 : Iio (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioo 0 1 := by
        ext v; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]; exact and_comm
      have hs2 : (Iio (1 : ℝ))ᶜ ∩ Ioi (0 : ℝ) = Ici 1 := by
        ext v
        simp only [mem_inter_iff, mem_compl_iff, mem_Iio, not_lt, mem_Ioi, mem_Ici]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩
      rw [Measure.restrict_restrict measurableSet_Iio, hs1,
        Measure.restrict_restrict measurableSet_Iio.compl, hs2] at h
      exact h.symm
    have h_Ioo :
        ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) < ⊤ := by
      have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.log 2) (Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
          intervalIntegrable_const
      have hint_rpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
      have hint_dom : IntegrableOn (fun v : ℝ ↦ Real.log 2 + α * v ^ (-(1 / 2 : ℝ)))
          (Ioo 0 1) volume :=
        hint_const.add (hint_rpow.const_mul α)
      have hle_dom :
          ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) ≤
            ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.log 2 + α * v ^ (-(1 / 2 : ℝ))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hv0 : 0 < v := hv.1
        have hv1 : v < 1 := hv.2
        have h1_le : 1 ≤ v ^ (-(α / 2)) := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hv0 hv1.le (by linarith)
        have hlog1 : Real.log (1 + v ^ (-(α / 2))) ≤ Real.log 2 + (α / 2) * (-Real.log v) := by
          have hsum_le : 1 + v ^ (-(α / 2)) ≤ 2 * v ^ (-(α / 2)) := by linarith
          calc
            Real.log (1 + v ^ (-(α / 2)))
              ≤ Real.log (2 * v ^ (-(α / 2))) := Real.log_le_log (by positivity) hsum_le
            _ = Real.log 2 + Real.log (v ^ (-(α / 2))) :=
                Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hv0 _).ne'
            _ = Real.log 2 + (α / 2) * (-Real.log v) := by rw [Real.log_rpow hv0]; ring
        have hlog2 : -Real.log v ≤ 2 * v ^ (-(1 / 2 : ℝ)) := by
          have hv_half : 0 < v ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hv0 _
          have hle := Real.log_le_sub_one_of_pos hv_half
          rw [Real.log_rpow hv0] at hle
          linarith
        have hbound : Real.log (1 + v ^ (-(α / 2))) ≤ Real.log 2 + α * v ^ (-(1 / 2 : ℝ)) := by
          nlinarith [hα_pos]
        exact ENNReal.ofReal_le_ofReal hbound
      exact lt_of_le_of_lt (hle_dom.trans (lintegral_ofReal_le_lintegral_eNorm _))
        hint_dom.hasFiniteIntegral
    have h_Ici :
        ∫⁻ v in Ici (1 : ℝ), ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) < ⊤ := by
      have hint_rpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(α / 2))) (Ici 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(α / 2) < -1) zero_lt_one).congr_set_ae
          Ioi_ae_eq_Ici.symm
      have hle_dom :
          ∫⁻ v in Ici (1 : ℝ), ENNReal.ofReal (Real.log (1 + v ^ (-(α / 2)))) ≤
            ∫⁻ v in Ici (1 : ℝ), ENNReal.ofReal (v ^ (-(α / 2))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
        have hv1 : 1 ≤ v := hv
        have hv0 : 0 < v := by linarith
        have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + v ^ (-(α / 2)) by positivity)
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact lt_of_le_of_lt (hle_dom.trans (lintegral_ofReal_le_lintegral_eNorm _))
        hint_rpow.hasFiniteIntegral
    rw [hsplit]
    exact ENNReal.add_lt_top.mpr ⟨h_Ioo, h_Ici⟩
  · exact lintegral_neg_log_interfererFactor_lt_top hα hθ hr ha0 ha1_lt

/-! #### Imaginary-Order Binomial Bounds and Exact Planar Integral (`m = i\omega`) -/

private theorem multichoose_succ_eq (r : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * Ring.multichoose r (k + 1) = (r + (k : ℝ)) * Ring.multichoose r k := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (k + 1)
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
    Polynomial.smeval_X, Polynomial.smeval_natCast, ← h0, Nat.factorial_succ] at h1
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have hfact : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hfact
  linarith

private theorem multichoose_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ Ring.multichoose r k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h := multichoose_succ_eq r m
    have hm1 : 0 < (m + 1 : ℝ) := by positivity
    have hprod : 0 ≤ (m + 1 : ℝ) * Ring.multichoose r (m + 1) := by
      rw [h]; positivity
    exact nonneg_of_mul_nonneg_right hprod hm1

private theorem choose_succ_eq_complex (z : ℂ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * Ring.choose z (k + 1) = (z - (k : ℂ)) * Ring.choose z k := by
  have h := Ring.choose_smul_choose z (k := k) (n := k + 1) (Nat.le_succ k)
  have hsub : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, hsub, Ring.choose_one_right] at h
  rw [h, mul_comm]

/-- Norm bound `\|\binom{z}{k}\| \le \mathrm{multichoose}(\|z\|, k)` for any `z \in \mathbb{C}`
and `k \in \mathbb{N}`. -/
theorem norm_choose_le_multichoose (z : ℂ) (k : ℕ) :
    ‖Ring.choose z k‖ ≤ Ring.multichoose ‖z‖ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : 0 < (m + 1 : ℝ) := by positivity
    have hc := congrArg norm (choose_succ_eq_complex z m)
    rw [norm_mul, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one] at hc
    have htri : ‖z - (m : ℂ)‖ ≤ ‖z‖ + (m : ℝ) := by
      simpa [Complex.norm_natCast] using norm_sub_le z (m : ℂ)
    have hstep : (m + 1 : ℝ) * ‖Ring.choose z (m + 1)‖ ≤
        (m + 1 : ℝ) * Ring.multichoose ‖z‖ (m + 1) := by
      rw [hc, multichoose_succ_eq]
      exact mul_le_mul htri ih (norm_nonneg _) (by positivity)
    exact le_of_mul_le_mul_left hstep hm1

/-- Specialized norm bound `\|\binom{i\omega}{k}\| \le \mathrm{multichoose}(|\omega|, k)`. -/
theorem norm_choose_I_mul_le (ω : ℝ) (k : ℕ) :
    ‖Ring.choose (Complex.I * (ω : ℂ)) k‖ ≤ Ring.multichoose |ω| k := by
  have hnorm : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    simp [Complex.norm_I, Complex.norm_real]
  simpa [hnorm] using norm_choose_le_multichoose (Complex.I * (ω : ℂ)) k

/-- Uniform bound `|\binom{\delta - 1}{n}| \le 1` for `\delta \in [0, 1]` and all `n : ℕ`. -/
theorem abs_choose_sub_one_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    |Ring.choose (δ - 1) n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h2 := Ring.choose_smul_choose (δ - 1) (k := m) (n := m + 1) (Nat.le_succ m)
    have hsub : m + 1 - m = 1 := Nat.add_sub_cancel_left m 1
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, hsub, Ring.choose_one_right] at h2
    push_cast at h2
    have hm1 : 0 < (m + 1 : ℝ) := by positivity
    have habs : (m + 1 : ℝ) * |Ring.choose (δ - 1) (m + 1)| =
        |δ - 1 - (m : ℝ)| * |Ring.choose (δ - 1) m| := by
      have := congrArg abs h2
      rw [abs_mul, abs_mul, abs_of_pos hm1] at this
      rw [this, mul_comm]
    have hfac : |δ - 1 - (m : ℝ)| ≤ (m + 1 : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hle : (m + 1 : ℝ) * |Ring.choose (δ - 1) (m + 1)| ≤ (m + 1 : ℝ) * 1 := by
      rw [habs]
      exact mul_le_mul hfac ih (abs_nonneg _) hm1.le
    exact le_of_mul_le_mul_left hle hm1

/-- Uniform termwise norm bound for the imaginary-order moment series:
`\|\binom{i\omega}{n+1} \binom{\delta - 1}{n} a^{n+1}\| \le \mathrm{multichoose}(|\omega|, n+1)
a^{n+1}`. -/
theorem norm_imagMoment_term_le {α a : ℝ} (hα : 2 < α) (ha0 : 0 ≤ a) (ω : ℝ) (n : ℕ) :
    ‖Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
      ((Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1) : ℝ) : ℂ)‖ ≤
      Ring.multichoose |ω| (n + 1) * a ^ (n + 1) := by
  have hδ0 : 0 ≤ pathLossRatio α := (pathLossRatio_pos (by linarith)).le
  have hδ1 : pathLossRatio α ≤ 1 := (pathLossRatio_lt_one hα).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ha0]
  calc
    ‖Ring.choose (Complex.I * (ω : ℂ)) (n + 1)‖ *
        (|Ring.choose (pathLossRatio α - 1) n| * a ^ (n + 1))
      ≤ Ring.multichoose |ω| (n + 1) * (1 * a ^ (n + 1)) :=
        mul_le_mul (norm_choose_I_mul_le ω (n + 1))
          (mul_le_mul_of_nonneg_right (abs_choose_sub_one_le_one hδ0 hδ1 n) (pow_nonneg ha0 _))
          (mul_nonneg (abs_nonneg _) (pow_nonneg ha0 _))
          (multichoose_nonneg (abs_nonneg ω) _)
    _ = Ring.multichoose |ω| (n + 1) * a ^ (n + 1) := by rw [one_mul]

/-- Summability of the imaginary-order moment series for `\alpha > 2`, `0 \le a < 1`, and
`\omega \in \mathbb{R}`. -/
theorem summable_imagMoment_series {α a : ℝ} (hα : 2 < α) (ha0 : 0 ≤ a) (ha1 : a < 1) (ω : ℝ) :
    Summable fun n : ℕ ↦
      Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
        ((Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1) : ℝ) : ℂ) := by
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
  have hdom : Summable fun n : ℕ ↦ Ring.multichoose |ω| (n + 1) * a ^ (n + 1) :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one ha_abs).summable.comp_injective
      Nat.succ_injective
  exact Summable.of_norm_bounded hdom (fun n ↦ norm_imagMoment_term_le hα ha0 ω n)

private theorem norm_one_sub_exp_I_mul_le (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ |t| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))).re = 1 - Real.cos t := by
      rw [mul_comm Complex.I (t : ℂ), Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))).im = -Real.sin t := by
      rw [mul_comm Complex.I (t : ℂ), Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
        zero_sub]
    rw [hre, him]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at this
      nlinarith
    have hsc := Real.sin_sq_add_cos_sq t
    rw [mul_pow, sq_abs]
    nlinarith
  have hle : ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 * |Real.sin (t / 2)| := by
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))),
      abs_nonneg (Real.sin (t / 2))]
  calc
    ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 * |Real.sin (t / 2)| := hle
    _ ≤ 2 * |t / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |t| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private theorem hasSum_one_sub_cpow_I_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (ω : ℝ) :
    HasSum (fun n : ℕ ↦
        Ring.choose (Complex.I * (ω : ℂ)) (n + 1) * (-1 : ℂ) ^ (n + 2) * (u : ℂ) ^ (n + 1))
      (1 - ((1 - u : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ))) := by
  have hz : ‖-(u : ℂ)‖ < 1 := by
    rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
  have hmem : (-(u : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hz
  have hps := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := Complex.I * (ω : ℂ))).hasSum
    hmem
  have hsimp : (fun k : ℕ ↦ binomialSeries ℂ (Complex.I * (ω : ℂ)) k (fun _ ↦ -(u : ℂ))) =
      fun k : ℕ ↦ Ring.choose (Complex.I * (ω : ℂ)) k * (-(u : ℂ)) ^ k := by
    ext k
    rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]
  rw [hsimp, zero_add] at hps
  have hshift := (hasSum_nat_add_iff' 1).mpr hps
  simp only [Finset.sum_range_one, pow_zero, mul_one, Ring.choose_zero_right] at hshift
  have hneg := hshift.neg
  have h1u : (1 : ℂ) + -(u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
  rw [h1u, neg_sub] at hneg
  refine hneg.congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul (u : ℂ), mul_pow, pow_succ (-1 : ℂ) (n + 1)]
  ring

/-- Integrability of the imaginary-order integrand
`x \mapsto 1 - (\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x)^{i\omega}` on
`EuclideanSpace ℝ (Fin 2)` for `\alpha > 2`, `\theta > 0`, `r > 0`, `0 \le a < 1`, and
`\omega \in \mathbb{R}`. -/
theorem integrable_one_sub_interfererFactor_cpow_I_mul {θ r α a : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a < 1) (ω : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℂ) - ((interfererFactor θ r α a x : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ))) volume := by
  have hα_pos : 0 < α := by linarith
  have h1a : 0 < 1 - a := by linarith
  simp_rw [interfererFactor_def]
  rw [integrable_planar_comp_pow_div_iff hθ hr hα_pos
    (fun u : ℝ ↦ (1 : ℂ) - ((1 - a / (1 + u) : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)))]
  have hbound_int : IntegrableOn
      (fun v : ℝ ↦ (|ω| * a / (1 - a)) * (1 + v ^ (α / 2)) ^ (-(1 : ℝ))) (Ioi 0) volume :=
    (integrableOn_radial_pow_one hα).const_mul (|ω| * a / (1 - a))
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ (1 : ℂ) - ((1 - a / (1 + v ^ (α / 2)) : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn
        (fun v : ℝ ↦ (1 : ℂ) - ((1 - a / (1 + v ^ (α / 2)) : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)))
        (Ioi (0 : ℝ)) := by
      refine continuousOn_const.sub (ContinuousOn.cpow ?_ continuousOn_const ?_)
      · refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine continuousOn_const.sub (continuousOn_const.div ?_ fun v hv ↦ ?_)
        · exact continuousOn_const.add (continuousOn_id.rpow_const fun v hv ↦ Or.inl (ne_of_gt hv))
        · have hv0 : 0 < v := hv
          positivity
      · intro v hv
        have hv0 : 0 < v := hv
        have hden : 1 < 1 + v ^ (α / 2) := by
          have : 0 < v ^ (α / 2) := Real.rpow_pos_of_pos hv0 _
          linarith
        have hpos : 0 < 1 - a / (1 + v ^ (α / 2)) := by
          have : a / (1 + v ^ (α / 2)) ≤ a := div_le_self ha0 hden.le
          linarith
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hpos))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hbound_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  have hden : 1 < 1 + v ^ (α / 2) := by
    have : 0 < v ^ (α / 2) := Real.rpow_pos_of_pos hv0 _
    linarith
  set u : ℝ := a / (1 + v ^ (α / 2))
  have hu0 : 0 ≤ u := div_nonneg ha0 (by linarith)
  have hua : u ≤ a := div_le_self ha0 hden.le
  have h1u : 0 < 1 - u := by linarith
  have hcpow : ((1 - u : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) =
      Complex.exp (Complex.I * ((ω * Real.log (1 - u) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1u.ne'),
      ← Complex.ofReal_log h1u.le]
    congr 1; push_cast; ring
  rw [hcpow]
  calc
    ‖(1 : ℂ) - Complex.exp (Complex.I * ((ω * Real.log (1 - u) : ℝ) : ℂ))‖
      ≤ |ω * Real.log (1 - u)| := norm_one_sub_exp_I_mul_le (ω * Real.log (1 - u))
    _ = |ω| * (-Real.log (1 - u)) := by
        rw [abs_mul, abs_of_nonpos (Real.log_nonpos h1u.le (by linarith))]
    _ ≤ |ω| * (u / (1 - a)) := mul_le_mul_of_nonneg_left (neg_log_one_sub_le_div hu0 hua ha1)
        (abs_nonneg ω)
    _ = (|ω| * a / (1 - a)) * (1 + v ^ (α / 2)) ^ (-(1 : ℝ)) := by
        simp only [u, Real.rpow_neg_one]; ring

/-- Exact 2D planar integral for imaginary order `m = i\omega`:
`\int_{\mathbb{R}^2} (1 - (\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x)^{i\omega})\,dx =
\pi r^2 \theta^\delta \Omega_\delta \sum_{n=0}^\infty \binom{i\omega}{n+1}
\binom{\delta-1}{n} a^{n+1}`. -/
theorem integral_one_sub_interfererFactor_cpow_I_mul {θ r α a : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a < 1) (ω : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ((1 : ℂ) - ((interfererFactor θ r α a x : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ))) =
        ((Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
          ∑' n : ℕ, Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            ((Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1) : ℝ) : ℂ) := by
  have hα_pos : 0 < α := by linarith
  have hδ0 : 0 < pathLossRatio α := pathLossRatio_pos hα_pos
  have hδ1 : pathLossRatio α < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta (pathLossRatio α) := omegaDelta_pos hδ0 hδ1
  simp_rw [interfererFactor_def]
  rw [integral_planar_comp_pow_div hθ hr hα_pos
    (fun u : ℝ ↦ (1 : ℂ) - ((1 - a / (1 + u) : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ))),
    Complex.real_smul]
  let F : ℕ → ℝ → ℂ := fun n v ↦
    Ring.choose (Complex.I * (ω : ℂ)) (n + 1) * (-1 : ℂ) ^ (n + 2) *
      ((a / (1 + v ^ (α / 2)) : ℝ) : ℂ) ^ (n + 1)
  have hF_eq : ∀ n : ℕ, ∀ v ∈ Ioi (0 : ℝ),
      F n v = (Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
        (((-1 : ℝ) ^ (n + 2) * a ^ (n + 1) : ℝ) : ℂ)) *
        (((1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro n v hv
    have hv0 : 0 < v := hv
    simp only [F]
    rw [← Complex.ofReal_pow, div_one_add_pow_eq_rpow_neg (Real.rpow_pos_of_pos hv0 _).le]
    push_cast; ring
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) volume := fun n ↦ by
    have hbase : IntegrableOn (fun v : ℝ ↦
        (Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
          (((-1 : ℝ) ^ (n + 2) * a ^ (n + 1) : ℝ) : ℂ)) *
          (((1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) (Ioi (0 : ℝ)) volume :=
      (Complex.ofRealCLM.integrable_comp (integrableOn_radial_pow hα (Nat.succ_pos n))).const_mul _
    exact hbase.congr_fun (fun v hv ↦ (hF_eq n v hv).symm) measurableSet_Ioi
  have hF_norm_int : ∀ n : ℕ,
      ∫ v in Ioi (0 : ℝ), ‖F n v‖ =
        ‖Ring.choose (Complex.I * (ω : ℂ)) (n + 1)‖ * a ^ (n + 1) *
          (|Ring.choose (pathLossRatio α - 1) n| * omegaDelta (pathLossRatio α)) := fun n ↦ by
    have hcongr : ∀ v ∈ Ioi (0 : ℝ),
        ‖F n v‖ = (‖Ring.choose (Complex.I * (ω : ℂ)) (n + 1)‖ * a ^ (n + 1)) *
          (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) := by
      intro v hv
      have hv0 : 0 < v := hv
      rw [hF_eq n v hv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_nonneg ha0, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      radial_beta_integral_eq_abs_choose_mul_omegaDelta hα n]
  have hF_sum : Summable fun n : ℕ ↦ ∫ v in Ioi (0 : ℝ), ‖F n v‖ := by
    have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
    have hdom : Summable fun n : ℕ ↦
        omegaDelta (pathLossRatio α) * (Ring.multichoose |ω| (n + 1) * a ^ (n + 1)) :=
      ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one ha_abs).summable.comp_injective
        Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hdom
    rw [hF_norm_int n]
    have h1 := norm_choose_I_mul_le ω (n + 1)
    have h2 := abs_choose_sub_one_le_one hδ0.le hδ1.le n
    have hmn : 0 ≤ Ring.multichoose |ω| (n + 1) * a ^ (n + 1) :=
      mul_nonneg (multichoose_nonneg (abs_nonneg ω) _) (pow_nonneg ha0 _)
    calc
      ‖Ring.choose (Complex.I * (ω : ℂ)) (n + 1)‖ * a ^ (n + 1) *
          (|Ring.choose (pathLossRatio α - 1) n| * omegaDelta (pathLossRatio α))
        ≤ Ring.multichoose |ω| (n + 1) * a ^ (n + 1) * (1 * omegaDelta (pathLossRatio α)) := by
          gcongr
      _ = omegaDelta (pathLossRatio α) * (Ring.multichoose |ω| (n + 1) * a ^ (n + 1)) := by ring
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      (1 : ℂ) - ((1 - a / (1 + v ^ (α / 2)) : ℝ) : ℂ) ^ (Complex.I * (ω : ℂ)) =
        ∑' n : ℕ, F n v := by
    intro v hv
    have hv0 : 0 < v := hv
    have hden : 1 < 1 + v ^ (α / 2) := by
      have : 0 < v ^ (α / 2) := Real.rpow_pos_of_pos hv0 _
      linarith
    have hu0 : 0 ≤ a / (1 + v ^ (α / 2)) := div_nonneg ha0 (by linarith)
    have hu1 : a / (1 + v ^ (α / 2)) < 1 := lt_of_le_of_lt (div_le_self ha0 hden.le) ha1
    exact (hasSum_one_sub_cpow_I_mul hu0 hu1 ω).tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n : ℕ,
      ∫ v in Ioi (0 : ℝ), F n v =
        ((omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
          (Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            ((Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1) : ℝ) : ℂ)) := fun n ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (hF_eq n), integral_const_mul]
    have hcoe : (∫ v in Ioi (0 : ℝ), (((1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =
        ((∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrableOn_radial_pow hα (Nat.succ_pos n))
    rw [hcoe]
    have hbeta := radial_beta_integral_eq_choose_mul_omegaDelta hα (k := n + 1) (Nat.succ_pos n)
    rw [Nat.add_sub_cancel] at hbeta
    have hr_eq : (-1 : ℝ) ^ (n + 2) * a ^ (n + 1) *
        (∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ))) =
        omegaDelta (pathLossRatio α) * (Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1)) := by
      calc
        (-1 : ℝ) ^ (n + 2) * a ^ (n + 1) *
            (∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)))
          = a ^ (n + 1) * ((-1 : ℝ) ^ (n + 2) *
              ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ))) := by ring
        _ = a ^ (n + 1) *
              (Ring.choose (pathLossRatio α - 1) n * omegaDelta (pathLossRatio α)) := by rw [hbeta]
        _ = omegaDelta (pathLossRatio α) *
              (Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1)) := by ring
    calc
      Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
          (((-1 : ℝ) ^ (n + 2) * a ^ (n + 1) : ℝ) : ℂ) *
          ((∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)
        = Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            (((-1 : ℝ) ^ (n + 2) * a ^ (n + 1) *
              ∫ v in Ioi (0 : ℝ), (1 + v ^ (α / 2)) ^ (-((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
            ((omegaDelta (pathLossRatio α) *
              (Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1)) : ℝ) : ℂ) := by rw [hr_eq]
      _ = ((omegaDelta (pathLossRatio α) : ℝ) : ℂ) *
            (Ring.choose (Complex.I * (ω : ℂ)) (n + 1) *
              ((Ring.choose (pathLossRatio α - 1) n * a ^ (n + 1) : ℝ) : ℂ)) := by
          push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← mul_assoc]
  congr 1
  push_cast; ring

/-! #### Negative-Order (`m = -1`) Exact Planar Integral -/

private theorem inv_interfererFactor_sub_one_eq {θ r α a : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    (ha1 : a < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (interfererFactor θ r α a x)⁻¹ - 1 =
      (a / (1 - a)) * (1 + ‖x‖ ^ α / (((1 - a) * θ) * r ^ α)) ^ (-(1 : ℝ)) := by
  rw [interfererFactor_def, Real.rpow_neg_one]
  set u : ℝ := ‖x‖ ^ α / (θ * r ^ α)
  have hu : 0 ≤ u := div_nonneg (Real.rpow_nonneg (norm_nonneg x) α)
    (mul_pos hθ (Real.rpow_pos_of_pos hr α)).le
  have h1a : 0 < 1 - a := by linarith
  have hden1 : 1 + u ≠ 0 := by linarith
  have hden2 : 1 - a + u ≠ 0 := by linarith
  have hfac : 1 - a / (1 + u) = (1 - a + u) / (1 + u) := by
    field_simp [hden1]; ring
  have hu' : ‖x‖ ^ α / (((1 - a) * θ) * r ^ α) = u / (1 - a) := by
    simp only [u]
    rw [div_div]
    congr 1; ring
  rw [hfac, inv_div, hu']
  field_simp [h1a.ne', hden2]
  ring

/-- Integrability of `x \mapsto (\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x)^{-1} - 1` on
`EuclideanSpace ℝ (Fin 2)` for `\alpha > 2`, `\theta > 0`, `r > 0`, and `a < 1`. -/
theorem integrable_inv_interfererFactor_sub_one {θ r α a : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (ha1 : a < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (interfererFactor θ r α a x)⁻¹ - 1) volume := by
  have hα_pos : 0 < α := by linarith
  have hθ' : 0 < (1 - a) * θ := mul_pos (by linarith) hθ
  simp_rw [inv_interfererFactor_sub_one_eq hθ hr ha1]
  rw [integrable_planar_comp_pow_div_iff hθ' hr hα_pos
    (fun u : ℝ ↦ (a / (1 - a)) * (1 + u) ^ (-(1 : ℝ)))]
  exact (integrableOn_radial_pow_one hα).const_mul (a / (1 - a))

/-- Exact 2D planar integral for negative order `m = -1`:
`\int_{\mathbb{R}^2} ((\mathrm{interfererFactor}\,\theta\,r\,\alpha\,a\,x)^{-1} - 1)\,dx =
\pi r^2 \theta^\delta \Omega_\delta \frac{a}{(1 - a)^{1 - \delta}}`. -/
theorem integral_inv_interfererFactor_sub_one {θ r α a : ℝ} (hα : 2 < α) (hθ : 0 < θ)
    (hr : 0 < r) (ha1 : a < 1) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ((interfererFactor θ r α a x)⁻¹ - 1) =
      Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
        (a / (1 - a) ^ (1 - pathLossRatio α)) := by
  have hα_pos : 0 < α := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hθ' : 0 < (1 - a) * θ := mul_pos h1a hθ
  simp_rw [inv_interfererFactor_sub_one_eq hθ hr ha1]
  rw [integral_planar_comp_pow_div hθ' hr hα_pos
    (fun u : ℝ ↦ (a / (1 - a)) * (1 + u) ^ (-(1 : ℝ))),
    smul_eq_mul, integral_const_mul]
  have h1 := radial_beta_integral_eq_choose_mul_omegaDelta hα (k := 1) le_rfl
  simp only [Nat.cast_one, Nat.reduceAdd, even_two, Even.neg_pow, one_pow, one_mul,
    Nat.sub_self, Ring.choose_zero_right] at h1
  rw [h1, Real.mul_rpow h1a.le hθ.le, Real.rpow_sub h1a, Real.rpow_one]
  have hpow_ne : (1 - a) ^ pathLossRatio α ≠ 0 := (Real.rpow_pos_of_pos h1a _).ne'
  field_simp [h1a.ne', hpow_ne]

end Papers.arxiv_2306_09787
