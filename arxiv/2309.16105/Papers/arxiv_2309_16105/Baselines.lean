module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR
public import Papers.arxiv_2309_16105.DitherQuantizer
public import Papers.arxiv_2309_16105.LayeredScheme
public import Papers.arxiv_2309_16105.Achievability
public import Papers.arxiv_2309_16105.AchievabilityDP
public import Papers.arxiv_2309_16105.Converse
public import Papers.arxiv_2309_16105.Matrix
public import Papers.arxiv_2309_16105.Precision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Appendix A Baselines, Source Counterexamples, and Non-Vacuity

Formalization of the two Appendix A baseline schemes (`appendix1.tex:5-33`, `main.tex:204-215`),
compiling counterexamples under standard Lean axioms for compiled-source formula and step
adjustments in `arXiv:2309.16105v1`, and joint non-vacuity witnesses inhabiting the hypotheses
of the main theorems.

## Main declarations

* `baseline1Point`, `baseline1CovK2`, `baseline1CovK1`, `baseline1_det_snr_01`,
  `baseline1_det_snr_02`, `baseline1_optimal_combining_01`, `baseline1_dp_variance_bound`:
  Appendix A Baseline 1 (complex-valued Shamir secret sharing, covariance determinants, SNRs,
  optimal combining coefficients, and post-processing DP variance bound).
* `iidAdditiveScheme`, `iidAdditiveScheme_inf_lmse`, `iidAdditiveScheme_inf_lmse_three_unit`,
  `iidAdditiveScheme_isTNodeDP`, `iidAdditiveScheme_optimal_noise_at_fixed_var`: Appendix A
  Baseline 2 (independent additive noise, exact variance-only LMSE, composition DP, and
  optimality of minimum-DP noise at fixed variance).
* `counterexample_thm_matrix_missing_factor_L`,
  `counterexample_precision_non_subtractive_quantizer`,
  `counterexample_precision_fourth_order_term`, `counterexample_precision_cauchy_schwarz_step`,
  `counterexample_precision_sum_d_bounded`, `counterexample_precision_alpha2_scaling`:
  standard-Lean-axioms counterexamples for compiled-source formula and scaling adjustments.
* `nonvacuity_achievability_and_converse`, `nonvacuity_bgw_remark1`, `nonvacuity_bgw_precision`:
  joint non-vacuity witnesses on non-degenerate parameters.

## Source correspondence

* `appendix1.tex`, Section `app:SS_staircase_lower` (lines 5–33).
* `main.tex`, Section `sec:summary` (lines 204–215).
* `matrix.tex`, `precision.tex` (counterexample witnesses).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Papers.arxiv_2309_16105

namespace Papers.arxiv_2309_16105

/-! ### 1. Appendix A, Baseline 1: Complex-Valued Shamir Secret Sharing -/

section Baseline1

/-- Evaluation point `x_i = exp(i · π · (i : ℝ) / 3)` for `i : Fin 3` in Appendix A Baseline 1
(`appendix1.tex:9`). -/
noncomputable def baseline1Point (i : Fin 3) : ℂ :=
  Complex.exp (Complex.I * (Real.pi * (i.1 : ℝ) / 3))

lemma baseline1Point_def (i : Fin 3) :
    baseline1Point i = Complex.exp (Complex.I * (Real.pi * (i.1 : ℝ) / 3)) := by rfl

lemma baseline1Point_zero : baseline1Point 0 = 1 := by simp [baseline1Point_def]

lemma baseline1Point_one :
    baseline1Point 1 = (1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
  rw [baseline1Point_def]
  have h : Complex.I * (Real.pi * ((1 : Fin 3).1 : ℝ) / 3) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    change Complex.I * (Real.pi * ((1 : ℕ) : ℝ) / 3) = _; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring

lemma baseline1Point_two :
    baseline1Point 2 = -(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
  rw [baseline1Point_def]
  have h : Complex.I * (Real.pi * ((2 : Fin 3).1 : ℝ) / 3) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    change Complex.I * (Real.pi * ((2 : ℕ) : ℝ) / 3) = _; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]; push_cast; ring

private lemma sqrt3_sq_real : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
private lemma sqrt3_cube_real : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sqrt3_sq_real]
private lemma sqrt3_mul_self_real : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

lemma baseline1Point_mul_star (i : Fin 3) :
    baseline1Point i * star (baseline1Point i) = 1 := by
  fin_cases i
  · change baseline1Point 0 * star (baseline1Point 0) = 1; simp [baseline1Point_zero]
  · change baseline1Point 1 * star (baseline1Point 1) = 1
    apply Complex.ext <;> simp [baseline1Point_one] <;> nlinarith [sqrt3_mul_self_real]
  · change baseline1Point 2 * star (baseline1Point 2) = 1
    apply Complex.ext <;> simp [baseline1Point_two] <;> nlinarith [sqrt3_mul_self_real]

/-- Noise covariance matrix `K₂` of `(x_i R₁ + x_i² R₂, x_j R₁ + x_j² R₂)` (`appendix1.tex:12`). -/
noncomputable def baseline1CovK2 (σSq : ℝ) (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let xi := baseline1Point i; let xj := baseline1Point j
  (σSq : ℂ) • !![xi * star xi + (xi * star xi) ^ 2, xi * star xj + (xi * star xj) ^ 2;
                 star xi * xj + (star xi * xj) ^ 2, xj * star xj + (xj * star xj) ^ 2]

/-- Signal-plus-noise covariance matrix `K₁` of `(Ã_i, Ã_j)` at unit signal variance
(`appendix1.tex:12`). -/
noncomputable def baseline1CovK1 (σSq : ℝ) (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 1; 1, 1] + baseline1CovK2 σSq i j

lemma baseline1CovK2_def (σSq : ℝ) (i j : Fin 3) :
    baseline1CovK2 σSq i j =
      (σSq : ℂ) •
        !![baseline1Point i * star (baseline1Point i) +
            (baseline1Point i * star (baseline1Point i)) ^ 2,
           baseline1Point i * star (baseline1Point j) +
            (baseline1Point i * star (baseline1Point j)) ^ 2;
           star (baseline1Point i) * baseline1Point j +
            (star (baseline1Point i) * baseline1Point j) ^ 2,
           baseline1Point j * star (baseline1Point j) +
            (baseline1Point j * star (baseline1Point j)) ^ 2] := by rfl

lemma baseline1CovK1_def (σSq : ℝ) (i j : Fin 3) :
    baseline1CovK1 σSq i j = !![(1 : ℂ), 1; 1, 1] + baseline1CovK2 σSq i j := by rfl

/-- Exact determinants and SNR `4 / σ_n²` for colluding pair `{0, 1}` in Appendix A Baseline 1
(`appendix1.tex:12`). -/
theorem baseline1_det_snr_01 (σSq : ℝ) :
    (baseline1CovK2 σSq 0 1).det = (σSq : ℂ) ^ 2 ∧
    (baseline1CovK1 σSq 0 1).det = (σSq : ℂ) ^ 2 + 4 * (σSq : ℂ) ∧
    (σSq ≠ 0 →
      (baseline1CovK1 σSq 0 1).det / (baseline1CovK2 σSq 0 1).det - 1 = 4 / (σSq : ℂ)) := by
  have hK2 : baseline1CovK2 σSq 0 1 =
      (σSq : ℂ) • !![(2 : ℂ), -(Complex.I * (Real.sqrt 3 : ℂ));
                     Complex.I * (Real.sqrt 3 : ℂ), 2] := by
    rw [baseline1CovK2_def, baseline1Point_mul_star 0, baseline1Point_mul_star 1,
      baseline1Point_zero, baseline1Point_one]
    congr 1; ext a b; fin_cases a <;> fin_cases b
    · simp; norm_num
    · apply Complex.ext
      · simp [sq]; ring_nf; rw [sqrt3_sq_real]; ring
      · simp [sq]; ring
    · apply Complex.ext
      · simp [sq]; ring_nf; rw [sqrt3_sq_real]; ring
      · simp [sq]; ring
    · simp; norm_num
  have hdet2 : (baseline1CovK2 σSq 0 1).det = (σSq : ℂ) ^ 2 := by
    rw [hK2, Matrix.det_fin_two]; apply Complex.ext <;> simp [sq]; nlinarith [sqrt3_mul_self_real]
  have hdet1 : (baseline1CovK1 σSq 0 1).det = (σSq : ℂ) ^ 2 + 4 * (σSq : ℂ) := by
    rw [baseline1CovK1_def, hK2, Matrix.det_fin_two]
    apply Complex.ext <;> simp [sq]; nlinarith [sqrt3_mul_self_real]
  refine ⟨hdet2, hdet1, fun hσ ↦ ?_⟩
  have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  rw [hdet1, hdet2]; field_simp [hσc]; ring

/-- Exact determinants and SNR `2 / σ_n²` for colluding pair `{0, 2}` in Appendix A Baseline 1
(`appendix1.tex:12`). -/
theorem baseline1_det_snr_02 (σSq : ℝ) :
    (baseline1CovK2 σSq 0 2).det = 3 * (σSq : ℂ) ^ 2 ∧
    (baseline1CovK1 σSq 0 2).det = 3 * (σSq : ℂ) ^ 2 + 6 * (σSq : ℂ) ∧
    (σSq ≠ 0 →
      (baseline1CovK1 σSq 0 2).det / (baseline1CovK2 σSq 0 2).det - 1 = 2 / (σSq : ℂ)) := by
  have hK2 : baseline1CovK2 σSq 0 2 = (σSq : ℂ) • !![(2 : ℂ), -1; -1, 2] := by
    rw [baseline1CovK2_def, baseline1Point_mul_star 0, baseline1Point_mul_star 2,
      baseline1Point_zero, baseline1Point_two]
    congr 1; ext a b; fin_cases a <;> fin_cases b
    · simp; norm_num
    · apply Complex.ext
      · simp [sq]; ring_nf; rw [sqrt3_sq_real]; ring
      · simp [sq]; ring
    · apply Complex.ext
      · simp [sq]; ring_nf; rw [sqrt3_sq_real]; ring
      · simp [sq]; ring
    · simp; norm_num
  have hdet2 : (baseline1CovK2 σSq 0 2).det = 3 * (σSq : ℂ) ^ 2 := by
    rw [hK2, Matrix.det_fin_two]; apply Complex.ext <;> simp [sq]; ring
  have hdet1 : (baseline1CovK1 σSq 0 2).det = 3 * (σSq : ℂ) ^ 2 + 6 * (σSq : ℂ) := by
    rw [baseline1CovK1_def, hK2, Matrix.det_fin_two]; apply Complex.ext <;> simp [sq]; ring
  refine ⟨hdet2, hdet1, fun hσ ↦ ?_⟩
  have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  rw [hdet1, hdet2]; field_simp [hσc]; ring

/-- Optimal unbiased complex combining coefficients `(d₀, d₁)` on colluding pair `{0, 1}` achieving
`d₀ + d₁ = 1` and effective complex noise variance `‖d₀ x₀ + d₁ x₁‖² + ‖d₀ x₀² + d₁ x₁²‖² = 1/4`
(`appendix1.tex:10-12`). -/
theorem baseline1_optimal_combining_01 :
    let d₀ : ℂ := (2 - Complex.I * (Real.sqrt 3 : ℂ)) / 4
    let d₁ : ℂ := (2 + Complex.I * (Real.sqrt 3 : ℂ)) / 4
    d₀ + d₁ = 1 ∧
    ‖d₀ * baseline1Point 0 + d₁ * baseline1Point 1‖ ^ 2 +
      ‖d₀ * baseline1Point 0 ^ 2 + d₁ * baseline1Point 1 ^ 2‖ ^ 2 = 1 / 4 := by
  intro d₀ d₁
  have hc1 : d₀ * baseline1Point 0 + d₁ * baseline1Point 1 =
      (3 + Complex.I * (Real.sqrt 3 : ℂ)) / 8 := by
    apply Complex.ext
    · simp [baseline1Point_zero, baseline1Point_one, d₀, d₁]; ring_nf; rw [sqrt3_sq_real]; ring
    · simp [baseline1Point_zero, baseline1Point_one, d₀, d₁]; ring
  have hc2 : d₀ * baseline1Point 0 ^ 2 + d₁ * baseline1Point 1 ^ 2 =
      (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 8 := by
    apply Complex.ext
    · simp [baseline1Point_zero, baseline1Point_one, d₀, d₁, sq]; ring_nf; rw [sqrt3_sq_real]; ring
    · simp [baseline1Point_zero, baseline1Point_one, d₀, d₁, sq]
      ring_nf; rw [sqrt3_cube_real]; ring
  have hn1 : ‖(3 + Complex.I * (Real.sqrt 3 : ℂ)) / 8‖ ^ 2 = 3 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofNat, Complex.normSq_apply]
    simp; nlinarith [sqrt3_mul_self_real]
  have hn2 : ‖(-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 8‖ ^ 2 = 1 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofNat, Complex.normSq_apply]
    simp; nlinarith [sqrt3_mul_self_real]
  exact ⟨by dsimp only [d₀, d₁]; ring, by rw [hc1, hc2, hn1, hn2]; norm_num⟩

/-- **Appendix A, Baseline 1 post-processing DP variance bound (`appendix1.tex:13-18`)**:
if complex-valued 3-node Shamir secret sharing `Ã_i = A + x_i R₁ + x_i² R₂` with independent
zero-mean `L²` noise `R₁, R₂` of second moment `σ_n²` satisfies `ε`-DP on the colluding pair
`(Ã₀, Ã₁)` for real inputs `|A₀ - A₁| ≤ 1`, then linear post-processing yields a real single-node
`ε`-DP additive noise variable of variance at most `σ_n² / 4 = 1 / SNR`, so
`(σ*(ε))² ≤ σ_n² / 4`. -/
theorem baseline1_dp_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R₁ R₂ : Ω → ℂ} {σSq ε : ℝ} (hε : 0 ≤ ε)
    (hR₁_lp : MemLp R₁ 2 P) (hR₂_lp : MemLp R₂ 2 P) (hIndep : IndepFun R₁ R₂ P)
    (hR₁_mean : ∫ ω, R₁ ω ∂P = 0) (hR₂_mean : ∫ ω, R₂ ω ∂P = 0)
    (hR₁_sq : ∫ ω, ‖R₁ ω‖ ^ 2 ∂P = σSq) (hR₂_sq : ∫ ω, ‖R₂ ω‖ ^ 2 ∂P = σSq)
    (hDP : ∀ A₀ A₁ : ℝ, |A₀ - A₁| ≤ 1 →
      InformationTheory.IsApproxIndistinguishable ε 0
        (P.map fun ω ↦ ((A₀ : ℂ) + baseline1Point 0 * R₁ ω + baseline1Point 0 ^ 2 * R₂ ω,
          (A₀ : ℂ) + baseline1Point 1 * R₁ ω + baseline1Point 1 ^ 2 * R₂ ω))
        (P.map fun ω ↦ ((A₁ : ℂ) + baseline1Point 0 * R₁ ω + baseline1Point 0 ^ 2 * R₂ ω,
          (A₁ : ℂ) + baseline1Point 1 * R₁ ω + baseline1Point 1 ^ 2 * R₂ ω))) :
    optimalDPVar ε ≤ σSq / 4 := by
  let d₀ : ℂ := (2 - Complex.I * (Real.sqrt 3 : ℂ)) / 4
  let d₁ : ℂ := (2 + Complex.I * (Real.sqrt 3 : ℂ)) / 4
  let c₁ : ℂ := d₀ * baseline1Point 0 + d₁ * baseline1Point 1
  let c₂ : ℂ := d₀ * baseline1Point 0 ^ 2 + d₁ * baseline1Point 1 ^ 2
  obtain ⟨hd_sum, hc_norm⟩ := baseline1_optimal_combining_01
  let Z : Ω → ℂ := fun ω ↦ c₁ * R₁ ω + c₂ * R₂ ω
  let Zre : Ω → ℝ := fun ω ↦ (Z ω).re
  let φ : ℂ × ℂ → ℝ := fun p ↦ (d₀ * p.1 + d₁ * p.2).re
  have hφ_meas : Measurable φ :=
    Complex.continuous_re.measurable.comp
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hZ_lp : MemLp Z 2 P := (hR₁_lp.const_mul c₁).add (hR₂_lp.const_mul c₂)
  have hZ_norm_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp
  have hR₁_norm_int : Integrable (fun ω ↦ ‖R₁ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hR₁_lp.aestronglyMeasurable).mp hR₁_lp
  have hR₂_norm_int : Integrable (fun ω ↦ ‖R₂ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hR₂_lp.aestronglyMeasurable).mp hR₂_lp
  have hZre_asm : AEStronglyMeasurable Zre P :=
    Complex.continuous_re.comp_aestronglyMeasurable hZ_lp.aestronglyMeasurable
  have hZre_lp : MemLp Zre 2 P := by
    rw [memLp_two_iff_integrable_sq hZre_asm]
    refine hZ_norm_int.mono' (hZre_asm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have habs : |(Z ω).re| ≤ ‖Z ω‖ := Complex.abs_re_le_norm (Z ω)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Zre]
    nlinarith [sq_abs (Z ω).re, abs_nonneg (Z ω).re, norm_nonneg (Z ω)]
  have hZre_meas : AEMeasurable Zre P := hZre_asm.aemeasurable
  let ν : Measure ℝ := P.map Zre
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hZre_meas).mpr inferInstance
  have hν_DP : IsSingleNodeDP ε ν := by
    rw [isSingleNodeDP_iff]; refine ⟨hε, hν_prob, fun A₀ A₁ hA ↦ ?_⟩
    have hmap_eq (A : ℝ) : ν.map (fun z ↦ A + z) =
        (P.map fun ω ↦ ((A : ℂ) + baseline1Point 0 * R₁ ω + baseline1Point 0 ^ 2 * R₂ ω,
          (A : ℂ) + baseline1Point 1 * R₁ ω + baseline1Point 1 ^ 2 * R₂ ω)).map φ := by
      have hR1m := hR₁_lp.aestronglyMeasurable.aemeasurable
      have hR2m := hR₂_lp.aestronglyMeasurable.aemeasurable
      have hpair_meas : AEMeasurable (fun ω ↦
          ((A : ℂ) + baseline1Point 0 * R₁ ω + baseline1Point 0 ^ 2 * R₂ ω,
           (A : ℂ) + baseline1Point 1 * R₁ ω + baseline1Point 1 ^ 2 * R₂ ω)) P :=
        ((aemeasurable_const.add (aemeasurable_const.mul hR1m)).add
          (aemeasurable_const.mul hR2m)).prodMk
        ((aemeasurable_const.add (aemeasurable_const.mul hR1m)).add
          (aemeasurable_const.mul hR2m))
      dsimp only [ν]
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZre_meas,
        AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hpair_meas]
      congr 1; ext ω; dsimp only [Function.comp_apply, φ, Zre, Z]
      have hlin : d₀ * ((A : ℂ) + baseline1Point 0 * R₁ ω + baseline1Point 0 ^ 2 * R₂ ω) +
          d₁ * ((A : ℂ) + baseline1Point 1 * R₁ ω + baseline1Point 1 ^ 2 * R₂ ω) =
          (A : ℂ) + (c₁ * R₁ ω + c₂ * R₂ ω) := by
        dsimp only [c₁, c₂]
        calc _ = (d₀ + d₁) * (A : ℂ) + (d₀ * baseline1Point 0 + d₁ * baseline1Point 1) * R₁ ω +
              (d₀ * baseline1Point 0 ^ 2 + d₁ * baseline1Point 1 ^ 2) * R₂ ω := by ring
          _ = _ := by rw [hd_sum, one_mul, add_assoc]
      rw [hlin]; simp
    rw [hmap_eq A₀, hmap_eq A₁]; exact (hDP A₀ A₁ hA).map hφ_meas
  have hν_lp : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZre_meas).mpr hZre_lp
  have hZre_mean : ∫ ω, Zre ω ∂P = 0 := by
    have h1 : ∫ ω, Zre ω ∂P = (∫ ω, Z ω ∂P).re :=
      Complex.reCLM.integral_comp_comm (hZ_lp.integrable one_le_two)
    have h2 : ∫ ω, Z ω ∂P = 0 := by
      dsimp only [Z]
      rw [integral_add ((hR₁_lp.integrable one_le_two).const_mul c₁)
        ((hR₂_lp.integrable one_le_two).const_mul c₂),
        integral_const_mul, integral_const_mul, hR₁_mean, hR₂_mean]; simp
    rw [h1, h2, Complex.zero_re]
  have hR₂star_lp : MemLp (fun ω ↦ star (R₂ ω)) 2 P := by
    have hasm : AEStronglyMeasurable (fun ω ↦ star (R₂ ω)) P :=
      Complex.continuous_conj.comp_aestronglyMeasurable hR₂_lp.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hasm]
    exact hR₂_norm_int.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hprod_int : Integrable (fun ω ↦ c₁ * R₁ ω * star (c₂ * R₂ ω)) P := by
    refine ((hR₁_lp.integrable_mul hR₂star_lp).const_mul (c₁ * star c₂)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply]; simp only [star_mul']; ring
  have hcross_int : ∫ ω, (c₁ * R₁ ω * star (c₂ * R₂ ω)).re ∂P = 0 := by
    have h0 : ∫ ω, R₁ ω * star (R₂ ω) ∂P = 0 := by
      have hind := (hIndep.comp measurable_id Complex.continuous_conj.measurable)
        |>.integral_fun_mul_eq_mul_integral hR₁_lp.aestronglyMeasurable
          hR₂star_lp.aestronglyMeasurable
      simpa [Function.comp_def, hR₁_mean] using hind
    have hcomm : ∫ ω, (c₁ * R₁ ω * star (c₂ * R₂ ω)).re ∂P =
        (∫ ω, c₁ * R₁ ω * star (c₂ * R₂ ω) ∂P).re := Complex.reCLM.integral_comp_comm hprod_int
    have heq : ∫ ω, c₁ * R₁ ω * star (c₂ * R₂ ω) ∂P =
        (c₁ * star c₂) * ∫ ω, R₁ ω * star (R₂ ω) ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp only [star_mul']; ring)
    rw [hcomm, heq, h0, mul_zero, Complex.zero_re]
  have hZ_norm_sq : ∫ ω, ‖Z ω‖ ^ 2 ∂P = σSq / 4 := by
    have hpt (ω : Ω) : ‖Z ω‖ ^ 2 =
        ‖c₁‖ ^ 2 * ‖R₁ ω‖ ^ 2 + ‖c₂‖ ^ 2 * ‖R₂ ω‖ ^ 2 +
          2 * (c₁ * R₁ ω * star (c₂ * R₂ ω)).re := by
      simp only [Z, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hi1 : Integrable (fun ω ↦ ‖c₁‖ ^ 2 * ‖R₁ ω‖ ^ 2) P := hR₁_norm_int.const_mul _
    have hi2 : Integrable (fun ω ↦ ‖c₂‖ ^ 2 * ‖R₂ ω‖ ^ 2) P := hR₂_norm_int.const_mul _
    have hi12 : Integrable (fun ω ↦ ‖c₁‖ ^ 2 * ‖R₁ ω‖ ^ 2 + ‖c₂‖ ^ 2 * ‖R₂ ω‖ ^ 2) P := hi1.add hi2
    have hi3 : Integrable (fun ω ↦ 2 * (c₁ * R₁ ω * star (c₂ * R₂ ω)).re) P :=
      (Complex.reCLM.integrable_comp hprod_int).const_mul 2
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hi12 hi3,
      integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
      hR₁_sq, hR₂_sq, hcross_int, mul_zero, add_zero, ← add_mul, hc_norm]; ring
  have hvar_le : variance id ν ≤ σSq / 4 := by
    dsimp only [ν]
    rw [variance_id_map hZre_meas, variance_eq_sub hZre_lp, hZre_mean, zero_pow two_ne_zero,
      sub_zero, ← hZ_norm_sq]
    refine integral_mono hZre_lp.integrable_sq hZ_norm_int fun ω ↦ ?_
    have habs : |(Z ω).re| ≤ ‖Z ω‖ := Complex.abs_re_le_norm (Z ω)
    dsimp only [Pi.pow_apply, Zre]
    nlinarith [sq_abs (Z ω).re, abs_nonneg (Z ω).re, norm_nonneg (Z ω)]
  exact le_trans (optimalDPVar_le_of_isSingleNodeDP hν_DP hν_lp) hvar_le

end Baseline1

/-! ### 2. Appendix A, Baseline 2: Independent Additive Noise -/

section Baseline2

/-- `N`-node i.i.d. additive noise coding scheme (`appendix1.tex:21-33`, `main.tex:213-215`):
each node receives `A + R̃_i, B + S̃_i` with i.i.d. noise draws from `μ`. -/
noncomputable def iidAdditiveScheme (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) : CodingScheme N where
  μR := Measure.pi (fun _ : Fin N ↦ μ)
  μS := Measure.pi (fun _ : Fin N ↦ μ)
  a := fun _ ↦ 1
  b := fun _ ↦ 1
  w := w
  w₀ := 0
  isProbR := inferInstance
  isProbS := inferInstance

lemma iidAdditiveScheme_def (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : Fin N → ℝ) :
    iidAdditiveScheme N μ w =
      ⟨Measure.pi (fun _ : Fin N ↦ μ), Measure.pi (fun _ : Fin N ↦ μ),
       fun _ ↦ 1, fun _ ↦ 1, w, 0, inferInstance, inferInstance⟩ := by rfl

@[simp] lemma iidAdditiveScheme_μR (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) : (iidAdditiveScheme N μ w).μR = Measure.pi (fun _ : Fin N ↦ μ) := by rfl
@[simp] lemma iidAdditiveScheme_μS (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) : (iidAdditiveScheme N μ w).μS = Measure.pi (fun _ : Fin N ↦ μ) := by rfl
@[simp] lemma iidAdditiveScheme_a (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) (i : Fin N) : (iidAdditiveScheme N μ w).a i = 1 := by rfl
@[simp] lemma iidAdditiveScheme_b (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) (i : Fin N) : (iidAdditiveScheme N μ w).b i = 1 := by rfl
@[simp] lemma iidAdditiveScheme_w (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) : (iidAdditiveScheme N μ w).w = w := by rfl
@[simp] lemma iidAdditiveScheme_w₀ (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) : (iidAdditiveScheme N μ w).w₀ = 0 := by rfl

private lemma iidAdditiveScheme_moments {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σSq : ℝ} (w : Fin N → ℝ) (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0)
    (hSq : ∫ x, x ^ 2 ∂μ = σSq) :
    let C := iidAdditiveScheme N μ w
    C.HasFiniteSecondMoment ∧ C.IsZeroMean ∧
    C.noiseCovR = σSq • (1 : Matrix (Fin N) (Fin N) ℝ) ∧
    C.noiseCovS = σSq • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  intro C
  obtain ⟨_, hLp, hMean, hCov⟩ := pi_linear_moments (fun _ : Fin N ↦ μ) σSq
    (fun _ ↦ hMem) (fun _ ↦ hZero) (fun _ ↦ hSq) (1 : Matrix (Fin N) (Fin N) ℝ)
  have hmap_id : (Measure.pi fun _ : Fin N ↦ μ).map
      (fun r ↦ (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ r) = Measure.pi (fun _ : Fin N ↦ μ) := by
    simp only [Matrix.one_mulVec]; exact Measure.map_id
  rw [hmap_id] at hLp hMean hCov
  have hSm : C.HasFiniteSecondMoment := (CodingScheme.hasFiniteSecondMoment_iff C).mpr ⟨hLp, hLp⟩
  have hZm : C.IsZeroMean := (CodingScheme.isZeroMean_iff C).mpr ⟨hMean, hMean⟩
  have hCovR : C.noiseCovR = σSq • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    rw [C.noiseCovR_eq_integral_mul hZm hSm i j, iidAdditiveScheme_μR, hCov i j,
      Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  exact ⟨hSm, hZm, hCovR, (by ext i j; simp [C] : C.noiseCovS = C.noiseCovR).trans hCovR⟩

lemma iidAdditiveScheme_hasFiniteSecondMoment {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0) :
    (iidAdditiveScheme N μ w).HasFiniteSecondMoment :=
  (iidAdditiveScheme_moments w hMem hZero rfl).1

lemma iidAdditiveScheme_isZeroMean {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0) :
    (iidAdditiveScheme N μ w).IsZeroMean :=
  (iidAdditiveScheme_moments w hMem hZero rfl).2.1

lemma iidAdditiveScheme_accNoiseCov {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σSq : ℝ} (w : Fin N → ℝ) (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0)
    (hSq : ∫ x, x ^ 2 ∂μ = σSq) (η : ℝ) :
    (iidAdditiveScheme N μ w).accNoiseCov η =
      (σSq * (2 * η + σSq)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  obtain ⟨_, _, hR, hS⟩ := iidAdditiveScheme_moments w hMem hZero hSq
  ext i j; rw [CodingScheme.accNoiseCov_apply, hR, hS]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- **Appendix A, Baseline 2 exact variance-only LMSE formula (`appendix1.tex:23`)**:
for any zero-mean `L²` noise law `μ` of variance `σSq > 0` and zero-mean `L²` inputs with
variance `η > 0`, the optimal linear MSE of `iidAdditiveScheme N μ w` depends only on `σSq`,
equals `η² σ² (2η + σ²) / (N η² + σ² (2η + σ²))`, and is attained at uniform weights. -/
theorem iidAdditiveScheme_inf_lmse {N : ℕ} {μ μA μB : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    {η σSq : ℝ} (hη : 0 < η) (hσ : 0 < σSq) (w : Fin N → ℝ)
    (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0) (hSq : ∫ x, x ^ 2 ∂μ = σSq)
    (hA : MemLp id 2 μA) (hB : MemLp id 2 μB)
    (hA0 : ∫ x, x ∂μA = 0) (hB0 : ∫ x, x ∂μB = 0)
    (hA2 : ∫ x, x ^ 2 ∂μA = η) (hB2 : ∫ x, x ^ 2 ∂μB = η) :
    let c : ℝ := σSq * (2 * η + σSq)
    let wStar : Fin N → ℝ := fun _ ↦ η ^ 2 / ((N : ℝ) * η ^ 2 + c)
    ((iidAdditiveScheme N μ w).withDecoder wStar 0).lmse μA μB =
      η ^ 2 * c / ((N : ℝ) * η ^ 2 + c) ∧
    sInf { v : ℝ | ∃ (w' : Fin N → ℝ) (w₀' : ℝ),
        v = ((iidAdditiveScheme N μ w).withDecoder w' w₀').lmse μA μB } =
      η ^ 2 * c / ((N : ℝ) * η ^ 2 + c) := by
  intro c wStar
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hden_pos : 0 < (N : ℝ) * η ^ 2 + c := by positivity
  have hZm := iidAdditiveScheme_isZeroMean w hMem hZero
  have hSm := iidAdditiveScheme_hasFiniteSecondMoment w hMem hZero
  have hAcc := iidAdditiveScheme_accNoiseCov w hMem hZero hSq η
  have hlmse_eq (w' : Fin N → ℝ) (w₀' : ℝ) :
      ((iidAdditiveScheme N μ w).withDecoder w' w₀').lmse μA μB =
        ((∑ i : Fin N, w' i) - 1) ^ 2 * η ^ 2 + c * (∑ i : Fin N, w' i ^ 2) + w₀' ^ 2 := by
    have hcov : ((iidAdditiveScheme N μ w).withDecoder w' w₀').accNoiseCov η =
        c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      convert hAcc using 1; ext i j; simp [CodingScheme.accNoiseCov_apply]
    rw [((iidAdditiveScheme N μ w).withDecoder w' w₀').lmse_eq_accNoiseCov
      (by simpa using hZm) (by simpa using hSm) hA hB hA0 hB0 hA2 hB2, hcov]
    simp only [CodingScheme.withDecoder_w, CodingScheme.withDecoder_a, CodingScheme.withDecoder_b,
      CodingScheme.withDecoder_w₀, iidAdditiveScheme_a, iidAdditiveScheme_b, mul_one,
      dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i : Fin N, w' i * (c * w' i) = c * ∑ i : Fin N, w' i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  have hatt : ((iidAdditiveScheme N μ w).withDecoder wStar 0).lmse μA μB =
      η ^ 2 * c / ((N : ℝ) * η ^ 2 + c) := by
    rw [hlmse_eq]
    simp only [wStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      zero_pow two_ne_zero, add_zero]
    field_simp [hden_pos.ne']; ring
  have hge (w' : Fin N → ℝ) (w₀' : ℝ) :
      η ^ 2 * c / ((N : ℝ) * η ^ 2 + c) ≤
        ((iidAdditiveScheme N μ w).withDecoder w' w₀').lmse μA μB := by
    rw [hlmse_eq]
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add,
        zero_sub, neg_sq, one_pow, one_mul, mul_zero, add_zero, mul_div_cancel_right₀ _ hc_pos.ne']
      nlinarith [sq_nonneg w₀']
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      set S : ℝ := ∑ i : Fin N, w' i
      have hcs : S ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, w' i ^ 2 := by
        simpa [S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) w'
      have hq : (S - 1) ^ 2 * η ^ 2 + c / (N : ℝ) * S ^ 2 ≤
          (S - 1) ^ 2 * η ^ 2 + c * (∑ i : Fin N, w' i ^ 2) + w₀' ^ 2 := by
        have h1 : c / (N : ℝ) * S ^ 2 ≤ c * ∑ i : Fin N, w' i ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]; nlinarith [hcs, hc_pos]
        nlinarith [sq_nonneg w₀']
      have hcomp : η ^ 2 * c / ((N : ℝ) * η ^ 2 + c) ≤
          (S - 1) ^ 2 * η ^ 2 + c / (N : ℝ) * S ^ 2 := by
        rw [div_le_iff₀ hden_pos]
        have hmul : ((S - 1) ^ 2 * η ^ 2 + c / (N : ℝ) * S ^ 2) * ((N : ℝ) * η ^ 2 + c) -
            η ^ 2 * c = (((N : ℝ) * η ^ 2 + c) * S - (N : ℝ) * η ^ 2) ^ 2 / (N : ℝ) := by
          field_simp [hNpos.ne']; ring
        linarith [div_nonneg (sq_nonneg (((N : ℝ) * η ^ 2 + c) * S - (N : ℝ) * η ^ 2)) hNpos.le]
      linarith
  refine ⟨hatt, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨η ^ 2 * c / ((N : ℝ) * η ^ 2 + c), by rintro _ ⟨w', w₀', rfl⟩; exact hge w' w₀'⟩
      ⟨wStar, 0, hatt.symm⟩
  · exact le_csInf ⟨_, wStar, 0, rfl⟩ (by rintro _ ⟨w', w₀', rfl⟩; exact hge w' w₀')

/-- Specialization of `iidAdditiveScheme_inf_lmse` to the Appendix A baseline setting `N = 3, η = 1`
(`appendix1.tex:3, 23`). -/
theorem iidAdditiveScheme_inf_lmse_three_unit {μ μA μB : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    {σSq : ℝ} (hσ : 0 < σSq) (w : Fin 3 → ℝ)
    (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0) (hSq : ∫ x, x ^ 2 ∂μ = σSq)
    (hA : MemLp id 2 μA) (hB : MemLp id 2 μB)
    (hA0 : ∫ x, x ∂μA = 0) (hB0 : ∫ x, x ∂μB = 0)
    (hA2 : ∫ x, x ^ 2 ∂μA = 1) (hB2 : ∫ x, x ^ 2 ∂μB = 1) :
    sInf { v : ℝ | ∃ (w' : Fin 3 → ℝ) (w₀' : ℝ),
        v = ((iidAdditiveScheme 3 μ w).withDecoder w' w₀').lmse μA μB } =
      σSq * (2 + σSq) / (3 + 2 * σSq + σSq ^ 2) := by
  have h := (iidAdditiveScheme_inf_lmse zero_lt_one hσ w hMem hZero hSq hA hB hA0 hB0 hA2 hB2).2
  rw [h]; norm_num; ring

/-- **Appendix A, Baseline 2 composition DP guarantee (`appendix1.tex:26-27`)**:
if each independent additive noise draw satisfies single-node `ε₀`-DP, then
`iidAdditiveScheme N μ w` satisfies `t`-node `(t * ε₀)`-DP. -/
theorem iidAdditiveScheme_isTNodeDP {N t : ℕ} {ε₀ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (w : Fin N → ℝ) (hDP : IsSingleNodeDP ε₀ μ) :
    IsTNodeDP (iidAdditiveScheme N μ w) t ((t : ℝ) * ε₀) := by
  rcases (isSingleNodeDP_iff ε₀ μ).mp hDP with ⟨hε₀, _, hsingle⟩
  rw [isTNodeDP_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg t) hε₀, fun T hT ↦ ?_⟩
  have hview (x₀ x₁ : ℝ) (hx : |x₀ - x₁| ≤ 1) :
      InformationTheory.IsApproxIndistinguishable ((t : ℝ) * ε₀) 0
        ((Measure.pi fun _ : Fin N ↦ μ).map fun r (i : T) ↦ 1 * x₀ + r i.1)
        ((Measure.pi fun _ : Fin N ↦ μ).map fun r (i : T) ↦ 1 * x₁ + r i.1) := by
    let f (x : ℝ) (k : Fin N) (y : ℝ) : ℝ := if k ∈ T then x + y else y
    have hf_meas (x : ℝ) (k : Fin N) : Measurable (f x k) := by
      dsimp only [f]; split_ifs
      · exact measurable_const.add measurable_id
      · exact measurable_id
    let Ψ (z : Fin N → ℝ) (i : T) : ℝ := z i.1
    have hΨ_meas : Measurable Ψ := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hfac (x : ℝ) :
        (Measure.pi fun _ : Fin N ↦ μ).map (fun r (i : T) ↦ 1 * x + r i.1) =
          (Measure.pi fun k : Fin N ↦ μ.map (f x k)).map Ψ := by
      have hfm : Measurable (fun (r : Fin N → ℝ) (k : Fin N) ↦ f x k (r k)) :=
        Measurable.of_eval fun k ↦ (hf_meas x k).comp (measurable_pi_apply k)
      rw [← Measure.pi_map_pi (fun k ↦ (hf_meas x k).aemeasurable), Measure.map_map hΨ_meas hfm]
      congr 1; ext r i; simp [Ψ, f, i.2]
    rw [hfac x₀, hfac x₁]
    let α_k : Fin N → ℝ := fun k ↦ if k ∈ T then ε₀ else 0
    have hind_k (k : Fin N) :
        InformationTheory.IsApproxIndistinguishable (α_k k) 0
          (μ.map (f x₀ k)) (μ.map (f x₁ k)) := by
      by_cases hk : k ∈ T
      · simp only [α_k, f, hk, ↓reduceIte]; exact hsingle x₀ x₁ hx
      · simp only [α_k, f, hk, ↓reduceIte, Measure.map_id']
        exact InformationTheory.isApproxIndistinguishable_zero_zero_refl μ
    have hpi := InformationTheory.IsApproxIndistinguishable.pi hind_k
    rw [show ∑ k : Fin N, α_k k = (t : ℝ) * ε₀ by simp [α_k, hT]] at hpi
    exact hpi.map hΨ_meas
  exact ⟨fun A₀ A₁ hA ↦ by simpa [CodingScheme.viewA_def] using hview A₀ A₁ hA,
    fun B₀ B₁ hB ↦ by simpa [CodingScheme.viewB_def] using hview B₀ B₁ hB⟩

/-- **Appendix A, Baseline 2 optimality of minimum-DP noise at fixed variance
(`appendix1.tex:30-33`)**: replacing any zero-mean noise distribution `μ` of variance `σSq` by
a zero-mean distribution `μ*` of the same variance `σSq` achieving stronger single-node privacy
`ε* ≤ ε₀` yields `t`-node `(t * ε*)`-DP (`t * ε* ≤ t * ε₀`) with the exact same optimal LMSE. -/
theorem iidAdditiveScheme_optimal_noise_at_fixed_var {N t : ℕ} {η σSq εStar ε₀ : ℝ}
    (hη : 0 < η) (hσ : 0 < σSq) (w : Fin N → ℝ)
    {μ μStar μA μB : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0) (hSq : ∫ x, x ^ 2 ∂μ = σSq)
    (hMemStar : MemLp id 2 μStar) (hZeroStar : ∫ x, x ∂μStar = 0)
    (hSqStar : ∫ x, x ^ 2 ∂μStar = σSq)
    (hDPStar : IsSingleNodeDP εStar μStar) (hε_le : εStar ≤ ε₀)
    (hA : MemLp id 2 μA) (hB : MemLp id 2 μB)
    (hA0 : ∫ x, x ∂μA = 0) (hB0 : ∫ x, x ∂μB = 0)
    (hA2 : ∫ x, x ^ 2 ∂μA = η) (hB2 : ∫ x, x ^ 2 ∂μB = η) :
    IsTNodeDP (iidAdditiveScheme N μStar w) t ((t : ℝ) * εStar) ∧
    (t : ℝ) * εStar ≤ (t : ℝ) * ε₀ ∧
    sInf { v : ℝ | ∃ (w' : Fin N → ℝ) (w₀' : ℝ),
        v = ((iidAdditiveScheme N μStar w).withDecoder w' w₀').lmse μA μB } =
      sInf { v : ℝ | ∃ (w' : Fin N → ℝ) (w₀' : ℝ),
        v = ((iidAdditiveScheme N μ w).withDecoder w' w₀').lmse μA μB } := by
  refine ⟨iidAdditiveScheme_isTNodeDP w hDPStar,
    mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg t), ?_⟩
  rw [(iidAdditiveScheme_inf_lmse hη hσ w hMemStar hZeroStar hSqStar hA hB hA0 hB0 hA2 hB2).2,
    (iidAdditiveScheme_inf_lmse hη hσ w hMem hZero hSq hA hB hA0 hB0 hA2 hB2).2]

end Baseline2

/-! ### 3. Counterexamples for Compiled-Source Formula and Step Adjustments -/

section Counterexamples

/-- Helper constructing the i.i.d. Rademacher `±1` distribution on `M × L` real matrices. -/
private noncomputable def rademacherMatrixMeasure (M L : ℕ) :
    Measure (Matrix (Fin M) (Fin L) ℝ) :=
  (Measure.pi fun _ : Fin M × Fin L ↦ TauCeti.Probability.rademacherMeasure).map
    (fun f m l ↦ f (m, l))

private lemma rademacherMatrixMeasure_props (M L : ℕ) :
    let μ := rademacherMatrixMeasure M L
    IsProbabilityMeasure μ ∧
    (∀ m l, MemLp (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) 2 μ) ∧
    (∀ m l, ∫ A, A m l ∂μ = 0) ∧
    (∀ m l, ∫ A, A m l ^ 2 ∂μ = 1) ∧
    (∀ m i j, i ≠ j → ∫ A, A m i * A m j ∂μ = 0) ∧
    ∫ A, matrixMaxNorm A ^ 2 ∂μ ≤ 1 := by
  intro μ
  let π := Measure.pi (fun _ : Fin M × Fin L ↦ TauCeti.Probability.rademacherMeasure)
  let e : (Fin M × Fin L → ℝ) → Matrix (Fin M) (Fin L) ℝ := fun f m l ↦ f (m, l)
  have he_meas : Measurable e :=
    Measurable.of_eval fun m ↦ Measurable.of_eval fun l ↦ measurable_pi_apply (m, l)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hrad_lp : MemLp id 2 TauCeti.Probability.rademacherMeasure := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  have hcoord_meas (m : Fin M) (l : Fin L) :
      Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply m)
  have hcoord_mp (m : Fin M) (l : Fin L) :
      MeasurePreserving (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m l) μ
        TauCeti.Probability.rademacherMeasure := by
    refine ⟨hcoord_meas m l, ?_⟩
    rw [show μ = π.map e from rfl, Measure.map_map (hcoord_meas m l) he_meas]
    exact (MeasureTheory.measurePreserving_eval _ (m, l)).map_eq
  have hmean (m : Fin M) (l : Fin L) : ∫ A, A m l ∂μ = 0 := by
    have h := integral_map (hcoord_meas m l).aemeasurable aestronglyMeasurable_id (μ := μ)
    rw [(hcoord_mp m l).map_eq] at h
    simpa using h.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hsq (m : Fin M) (l : Fin L) : ∫ A, A m l ^ 2 ∂μ = 1 := by
    have h := integral_map (hcoord_meas m l).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable (μ := μ)
    rw [(hcoord_mp m l).map_eq] at h
    have h2 : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
      rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]; simp
    simpa using h.symm.trans h2
  have hcross (m : Fin M) (i j : Fin L) (hij : i ≠ j) :
      ∫ A, A m i * A m j ∂μ = 0 := by
    have hmeas : Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m i * A m j) :=
      (hcoord_meas m i).mul (hcoord_meas m j)
    change ∫ A, (fun A : Matrix (Fin M) (Fin L) ℝ ↦ A m i * A m j) A ∂(π.map e) = 0
    rw [integral_map he_meas.aemeasurable hmeas.aestronglyMeasurable]
    have hind := (ProbabilityTheory.iIndepFun_pi
      (X := fun (_ : Fin M × Fin L) (y : ℝ) ↦ y)
      (μ := fun _ ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ aemeasurable_id)).indepFun (show (m, i) ≠ (m, j) by simp [hij])
    have hpi_lp (p : Fin M × Fin L) : MemLp (fun f : Fin M × Fin L → ℝ ↦ f p) 2 π :=
      hrad_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval _ p)
    rw [hind.integral_fun_mul_eq_mul_integral (hpi_lp (m, i)).aestronglyMeasurable
      (hpi_lp (m, j)).aestronglyMeasurable]
    have hm_i : ∫ f : Fin M × Fin L → ℝ, f (m, i) ∂π = 0 := by
      have h := integral_map (measurable_pi_apply (m, i)).aemeasurable aestronglyMeasurable_id
        (μ := π)
      rw [(MeasureTheory.measurePreserving_eval _ (m, i)).map_eq] at h
      simpa using h.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
    rw [hm_i, zero_mul]
  have hmax : ∫ A, matrixMaxNorm A ^ 2 ∂μ ≤ 1 := by
    have hae_all : ∀ᵐ A ∂μ, ∀ p : Fin M × Fin L, A p.1 p.2 = 1 ∨ A p.1 p.2 = -1 :=
      ae_all_iff.mpr fun p ↦
        TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (hcoord_mp p.1 p.2).map_eq
    have hae_le : ∀ᵐ A ∂μ, matrixMaxNorm A ^ 2 ≤ (1 : ℝ) := by
      filter_upwards [hae_all] with A hA
      have hnorm : matrixMaxNorm A ≤ 1 := by
        rw [matrixMaxNorm_def]
        by_cases hne : (Set.range fun p : Fin M × Fin L ↦ |A p.1 p.2|).Nonempty
        · exact csSup_le hne fun _ ⟨p, hp⟩ ↦ hp ▸ by rcases hA p with h | h <;> simp [h]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
      nlinarith [matrixMaxNorm_nonneg A]
    have hm : Measurable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ matrixMaxNorm A) := by
      by_cases hne : (Finset.univ : Finset (Fin M × Fin L)).Nonempty
      · have heq : (fun A : Matrix (Fin M) (Fin L) ℝ ↦ matrixMaxNorm A) =
            fun A ↦ Finset.univ.sup' hne fun p : Fin M × Fin L ↦ |A p.1 p.2| := by
          funext A; rw [matrixMaxNorm_def]; obtain ⟨p₀, _⟩ := hne
          refine le_antisymm (csSup_le ⟨_, p₀, rfl⟩ fun _ ⟨p, hp⟩ ↦ hp ▸
              Finset.le_sup' (f := fun q : Fin M × Fin L ↦ |A q.1 q.2|) (Finset.mem_univ p))
            (Finset.sup'_le _ _ fun p _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩)
        have hmeas_sup : Measurable (Finset.univ.sup' hne
            fun (p : Fin M × Fin L) (A : Matrix (Fin M) (Fin L) ℝ) ↦ |A p.1 p.2|) :=
          Finset.measurable_sup' hne fun p _ ↦ continuous_abs.measurable.comp (hcoord_meas p.1 p.2)
        rw [heq]; convert hmeas_sup using 1; funext A; simp [Finset.sup'_apply]
      · have heq : (fun A : Matrix (Fin M) (Fin L) ℝ ↦ matrixMaxNorm A) = fun _ ↦ 0 := by
          funext A; rw [matrixMaxNorm_def]
          rw [Set.range_eq_empty_iff.mpr ⟨fun p ↦ hne ⟨p, Finset.mem_univ p⟩⟩, Real.sSup_empty]
        rw [heq]; exact measurable_const
    have hint_max : Integrable (fun A : Matrix (Fin M) (Fin L) ℝ ↦ matrixMaxNorm A ^ 2) μ :=
      (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
        (by filter_upwards [hae_le] with A hA; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hA)
    calc ∫ A, matrixMaxNorm A ^ 2 ∂μ ≤ ∫ _ : Matrix (Fin M) (Fin L) ℝ, (1 : ℝ) ∂μ :=
          integral_mono_ae hint_max (integrable_const 1) hae_le
      _ = 1 := by simp
  exact ⟨hprob, fun m l ↦ hrad_lp.comp_measurePreserving (hcoord_mp m l), hmean, hsq, hcross, hmax⟩

private lemma isMatrixInputPair_rademacher (M L K : ℕ) :
    IsMatrixInputPair M L K 1 (rademacherMatrixMeasure M L) (rademacherMatrixMeasure L K) := by
  obtain ⟨hPA, hLA, hA0, _, hAcross, hAmax⟩ := rademacherMatrixMeasure_props M L
  obtain ⟨hPB, hLB, hB0, _, _, hBmax⟩ := rademacherMatrixMeasure_props L K
  exact (isMatrixInputPair_iff M L K 1 _ _).mpr ⟨hPA, hPB, hLA, hLB, hA0, hB0, hAmax, hBmax,
    fun m _ i j hij ↦ by rw [hAcross m i j hij, zero_mul]⟩

/-- **Counterexample (`matrix.tex:84-87`, `arXiv:2309.16105v1`, inner-dimension factor `L`)**:
for `M = 1, L = 2, K = 1`, `N = 1`, `η = 1`, there exist a scalar zero-mean finite-second-moment
coding scheme `C` with `C.w₀ = 0` and matrix inputs `(μA, μB)` satisfying Assumption 6.1 such that
`(C.matrixExtension 1 2 1).matrixLMSE μA μB = 3 / 2 > 3 / 4 = sup LMSE(C)`. -/
theorem counterexample_thm_matrix_missing_factor_L :
    ∃ (C : CodingScheme 1)
      (μA : Measure (Matrix (Fin 1) (Fin 2) ℝ)) (μB : Measure (Matrix (Fin 2) (Fin 1) ℝ)),
      C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧ C.w₀ = 0 ∧
      IsMatrixInputPair 1 2 1 1 μA μB ∧
      sSup { v : ℝ | ∃ νA νB, IsInputDist 1 νA ∧ IsInputDist 1 νB ∧ v = C.lmse νA νB } <
        (C.matrixExtension 1 2 1).matrixLMSE μA μB := by
  let C : CodingScheme 1 := iidAdditiveScheme 1 unitLaplace (fun _ ↦ 1 / 4)
  have hZm : C.IsZeroMean :=
    iidAdditiveScheme_isZeroMean _ memLp_id_unitLaplace integral_id_unitLaplace
  have hSm : C.HasFiniteSecondMoment :=
    iidAdditiveScheme_hasFiniteSecondMoment _ memLp_id_unitLaplace integral_id_unitLaplace
  have hPair := isMatrixInputPair_rademacher 1 2 1
  have hmat := thm_matrix_lmse_eq_of_var_eq (M := 1) (L := 2) (K := 1) hZm hSm rfl
    zero_lt_one zero_lt_one zero_le_one hPair
    (rademacherMatrixMeasure_props 1 2).2.2.2.1 (rademacherMatrixMeasure_props 2 1).2.2.2.1
  have hsup : sSup { v : ℝ | ∃ νA νB, IsInputDist 1 νA ∧ IsInputDist 1 νB ∧ v = C.lmse νA νB } =
      3 / 4 := by
    rw [C.sSup_lmse_eq_rademacherScaledMeasure hZm hSm zero_le_one]
    have hAcc := iidAdditiveScheme_accNoiseCov (N := 1) (fun _ ↦ (1 / 4 : ℝ))
      memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace 1
    have := isProbabilityMeasure_rademacherScaledMeasure 1
    rw [C.lmse_eq_accNoiseCov hZm hSm (memLp_id_rademacherScaledMeasure 1)
      (memLp_id_rademacherScaledMeasure 1) (integral_id_rademacherScaledMeasure 1)
      (integral_id_rademacherScaledMeasure 1) (integral_sq_rademacherScaledMeasure zero_le_one)
      (integral_sq_rademacherScaledMeasure zero_le_one), hAcc]
    simp [C, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]; norm_num
  exact ⟨C, rademacherMatrixMeasure 1 2, rademacherMatrixMeasure 2 1,
    hZm, hSm, rfl, hPair, by rw [hmat, hsup]; norm_num⟩

/-- **Counterexample (`precision.tex:44`, `arXiv:2309.16105v1`, non-subtractive quantizer)**:
for `Δ = 1` and `D ~ Uniform(-1/2, 1/2)`, the unshifted formula
`Q(x, d) = latticeRound 1 x + d` has error expectation `0` at `x = 0` and `1/4` at `x = 1/4`,
so the quantization error `x - Q(x, D)` is not independent of `x`. -/
theorem counterexample_precision_non_subtractive_quantizer :
    let μD : Measure ℝ := TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2)
    (∫ d, (0 - (latticeRound 1 0 + d)) ∂μD = 0) ∧
    (∫ d, ((1 / 4 : ℝ) - (latticeRound 1 (1 / 4) + d)) ∂μD = 1 / 4) ∧
    (∫ d, (0 - (latticeRound 1 0 + d)) ∂μD ≠
      ∫ d, ((1 / 4 : ℝ) - (latticeRound 1 (1 / 4) + d)) ∂μD) := by
  intro μD
  have hab : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have hprob : IsProbabilityMeasure μD :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hint_id : Integrable (fun d : ℝ ↦ d) μD :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hmean : ∫ d, d ∂μD = 0 := by
    dsimp only [μD]; rw [TauCeti.Probability.integral_id_uniformMeasure hab]; norm_num
  have hr0 : latticeRound 1 0 = 0 := by
    rw [latticeRound_eq_mul_bucket,
      latticeBucket_eq_zero_of_mem_Ioc zero_lt_one (by norm_num : (0 : ℝ) ∈ Set.Ioc _ _)]; simp
  have hr14 : latticeRound 1 (1 / 4) = 0 := by
    rw [latticeRound_eq_mul_bucket,
      latticeBucket_eq_zero_of_mem_Ioc zero_lt_one (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioc _ _)]; simp
  have h0 : ∫ d, (0 - (latticeRound 1 0 + d)) ∂μD = 0 := by
    rw [hr0]
    simpa [zero_add, zero_sub] using
      (integral_neg (f := fun d : ℝ ↦ d) (μ := μD)).trans (by simp [hmean])
  have h14 : ∫ d, ((1 / 4 : ℝ) - (latticeRound 1 (1 / 4) + d)) ∂μD = 1 / 4 := by
    rw [hr14, show (fun d : ℝ ↦ (1 / 4 : ℝ) - (0 + d)) = fun d ↦ (1 / 4 : ℝ) - d by ext d; ring,
      integral_sub (integrable_const (1 / 4 : ℝ)) hint_id, hmean]; simp
  exact ⟨h0, h14, by rw [h0, h14]; norm_num⟩

/-- **Counterexample (`precision.tex:77`, `arXiv:2309.16105v1`, fourth-order quantization term)**:
for `N = 2, t = 1`, `C = layeredScheme 2 1 1 1 1 unitLaplace`, `Δ = 1`, `d = fun _ ↦ 1`,
and `μA = μB = rademacherScaledMeasure 1` (unit-variance zero-mean inputs), the exact quantized
MSE exceeds the truncated two-term formula omitting `∑ i, d i ^ 2 * (Δ ^ 2 / 12) ^ 2` by
`2 * (1 / 12) ^ 2 = 1 / 72 > 0`. -/
theorem counterexample_precision_fourth_order_term :
    let C : CodingScheme 2 := layeredScheme 2 1 1 1 1 unitLaplace
    let μA : Measure ℝ := rademacherScaledMeasure 1
    let μB : Measure ℝ := rademacherScaledMeasure 1
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let truncated : ℝ :=
      (C.withDecoder d 0).lmse μA μB +
        ∑ i : Fin 2, d i ^ 2 *
          (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
            (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB))) * ((1 : ℝ) ^ 2 / 12))
    truncated < C.quantizedLMSE 1 d μA μB ∧
      C.quantizedLMSE 1 d μA μB - truncated = 1 / 72 := by
  intro C μA μB d truncated
  have hSm : C.HasFiniteSecondMoment :=
    layeredScheme_hasFiniteSecondMoment memLp_id_unitLaplace integral_id_unitLaplace
      integral_sq_unitLaplace
  have _ := isProbabilityMeasure_rademacherScaledMeasure 1
  have hA : MemLp id 2 μA := memLp_id_rademacherScaledMeasure 1
  have hB : MemLp id 2 μB := memLp_id_rademacherScaledMeasure 1
  have hdec := C.quantizedLMSE_eq hSm zero_lt_one d hA hB
  have hdiff : C.quantizedLMSE 1 d μA μB - truncated = 1 / 72 := by
    rw [hdec]; dsimp only [truncated, d]; simp [Fin.sum_univ_two]; ring
  exact ⟨by linarith, hdiff⟩

/-- **Counterexample (`precision.tex:105`, `arXiv:2309.16105v1`, Cauchy-Schwarz denominator)**:
at `t = 1` and `d = ![1, 1]`, `(d 0 + d 1)² / 1 = 4 > 2 = d 0² + d 1²`, refuting the intermediate
inequality `∑_{i=1}^{t+1} d_i² ≥ (∑_{i=1}^{t+1} d_i)² / t`. -/
theorem counterexample_precision_cauchy_schwarz_step :
    let d : Fin 2 → ℝ := ![1, 1]
    (∑ i : Fin 2, d i ^ 2) < (∑ i : Fin 2, d i) ^ 2 / (1 : ℝ) := by
  intro d; simp [d, Fin.sum_univ_two]; norm_num

/-- **Counterexample (`precision.tex:135`, `arXiv:2309.16105v1`, boundedness of `d̄* + d_{t+1}*`)**:
for every `α₁ > 0` and every `q ≥ 0`, the unique global minimizer `(d̄*, d_{t+1}*)` of the
quadratic objective `(u + v - 1)² + 2 (u(1 + α₁) + v)² + (u(1 + α₁)² + v)² + q (u + v)²` at
`x = 1` satisfies `d̄* + d_{t+1}* = (6 + 4 α₁ + α₁²) / (8 + 8 α₁ + 3 α₁² + q (6 + 4 α₁ + α₁²))`,
hence `|d̄* + d_{t+1}*| ≤ 1` uniformly in `α₁ > 0` (so `|d̄* + d_{t+1}*| ≥ c'' / α₁` fails as
`α₁ → 0`, even though `|d̄*|` and `|d_{t+1}*|` individually grow as `Θ(1 / α₁)`). -/
theorem counterexample_precision_sum_d_bounded :
    let Q (α₁ q u v : ℝ) : ℝ :=
      (u + v - 1) ^ 2 + 2 * (u * (1 + α₁) + v) ^ 2 +
        (u * (1 + α₁) ^ 2 + v) ^ 2 + q * (u + v) ^ 2
    let denom (α₁ q : ℝ) : ℝ :=
      8 + 8 * α₁ + 3 * α₁ ^ 2 + q * (6 + 4 * α₁ + α₁ ^ 2)
    let uStar (α₁ q : ℝ) : ℝ := -(4 + α₁) / (α₁ * denom α₁ q)
    let vStar (α₁ q : ℝ) : ℝ := (1 + α₁) * (4 + 3 * α₁ + α₁ ^ 2) / (α₁ * denom α₁ q)
    (∀ {α₁ q : ℝ}, 0 < α₁ → 0 ≤ q →
      (∀ u v : ℝ, Q α₁ q (uStar α₁ q) (vStar α₁ q) ≤ Q α₁ q u v) ∧
      uStar α₁ q + vStar α₁ q = (6 + 4 * α₁ + α₁ ^ 2) / denom α₁ q ∧
      |uStar α₁ q + vStar α₁ q| ≤ 1) ∧
    (∀ {q : ℝ}, 0 ≤ q →
      ¬ ∃ αBar > 0, ∃ c'' > 0, ∀ α₁ : ℝ, 0 < α₁ → α₁ < αBar →
        c'' / α₁ ≤ |uStar α₁ q + vStar α₁ q|) := by
  intro Q denom uStar vStar
  have hmain : ∀ {α₁ q : ℝ}, 0 < α₁ → 0 ≤ q →
      (∀ u v : ℝ, Q α₁ q (uStar α₁ q) (vStar α₁ q) ≤ Q α₁ q u v) ∧
      uStar α₁ q + vStar α₁ q = (6 + 4 * α₁ + α₁ ^ 2) / denom α₁ q ∧
      |uStar α₁ q + vStar α₁ q| ≤ 1 := by
    intro α₁ q hα hq
    have hden_pos : 0 < denom α₁ q := by
      dsimp only [denom]
      nlinarith [sq_nonneg α₁, mul_nonneg hq (by nlinarith : 0 ≤ 6 + 4 * α₁ + α₁ ^ 2)]
    have hsum : uStar α₁ q + vStar α₁ q = (6 + 4 * α₁ + α₁ ^ 2) / denom α₁ q := by
      dsimp only [uStar, vStar]; field_simp [hα.ne', hden_pos.ne']; ring
    have habs : |uStar α₁ q + vStar α₁ q| ≤ 1 := by
      rw [hsum, abs_of_pos (div_pos (by nlinarith) hden_pos), div_le_one hden_pos]
      dsimp only [denom]; nlinarith [mul_nonneg hq (by nlinarith : 0 ≤ 6 + 4 * α₁ + α₁ ^ 2)]
    refine ⟨fun u v ↦ ?_, hsum, habs⟩
    set du := u - uStar α₁ q; set dv := v - vStar α₁ q
    have hdiff : Q α₁ q u v - Q α₁ q (uStar α₁ q) (vStar α₁ q) =
        (du + dv) ^ 2 + 2 * (du * (1 + α₁) + dv) ^ 2 +
          (du * (1 + α₁) ^ 2 + dv) ^ 2 + q * (du + dv) ^ 2 := by
      rw [show u = uStar α₁ q + du by dsimp only [du]; ring,
        show v = vStar α₁ q + dv by dsimp only [dv]; ring]
      dsimp only [Q, uStar, vStar, denom]; field_simp [hα.ne', hden_pos.ne']; ring
    linarith [show 0 ≤ (du + dv) ^ 2 + 2 * (du * (1 + α₁) + dv) ^ 2 +
      (du * (1 + α₁) ^ 2 + dv) ^ 2 + q * (du + dv) ^ 2 by positivity]
  refine ⟨hmain, fun hq ⟨αBar, hαBar, c'', hc'', hbd⟩ ↦ ?_⟩
  let α₁ : ℝ := min (αBar / 2) (c'' / 2)
  have hα_pos : 0 < α₁ := lt_min (by linarith) (by linarith)
  have h1 := (hmain hα_pos hq).2.2
  have h2 := hbd α₁ hα_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have h3 : 2 ≤ c'' / α₁ :=
    (le_div_iff₀ hα_pos).mpr (by linarith [min_le_right (αBar / 2) (c'' / 2)])
  linarith

/-- **Counterexample (`precision.tex:145`, `arXiv:2309.16105v1`, Section 7.3 exponent `α₂`)**:
for every `α₁ ∈ (0, 1)`, choosing `α₂ = α₁ ^ (2 / 3 : ℝ)` as written in `precision.tex:145`
makes `(α₂ ^ 2 / α₁) ^ 2 = α₁ ^ (2 / 3 : ℝ) > α₁`, so the squared error ratio does not decay
faster than `δ = Θ(α₁)` (unlike `α₂ = α₁ ^ (4 / 5 : ℝ)`, where `(α₂ ^ 2 / α₁) ^ 2 = α₁^(6/5) < α₁`).
-/
theorem counterexample_precision_alpha2_scaling {α₁ : ℝ} (h0 : 0 < α₁) (h1 : α₁ < 1) :
    let α₂_paper : ℝ := α₁ ^ (2 / 3 : ℝ)
    let α₂_repaired : ℝ := α₁ ^ (4 / 5 : ℝ)
    α₁ < (α₂_paper ^ 2 / α₁) ^ 2 ∧ (α₂_repaired ^ 2 / α₁) ^ 2 < α₁ := by
  intro α₂_paper α₂_repaired
  have hsq_p : (α₂_paper ^ 2 / α₁) ^ 2 = α₁ ^ (2 / 3 : ℝ) := by
    dsimp only [α₂_paper]
    rw [← Real.rpow_natCast (α₁ ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul h0.le,
      ← Real.rpow_sub_one h0.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul h0.le]
    congr 1; norm_num
  have hsq_r : (α₂_repaired ^ 2 / α₁) ^ 2 = α₁ ^ (6 / 5 : ℝ) := by
    dsimp only [α₂_repaired]
    rw [← Real.rpow_natCast (α₁ ^ (4 / 5 : ℝ)) 2, ← Real.rpow_mul h0.le,
      ← Real.rpow_sub_one h0.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul h0.le]
    congr 1; norm_num
  rw [hsq_p, hsq_r]
  refine ⟨?_, ?_⟩
  · simpa using Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by norm_num : (2 / 3 : ℝ) < 1)
  · simpa using Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by norm_num : (1 : ℝ) < 6 / 5)

end Counterexamples

/-! ### 4. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint non-vacuity witness for achievability, converse, DP, and matrix extension**:
for non-degenerate parameters `N = 3, t = 2, η = 1, M = L = K = 2`, the explicit layered coding
scheme `(layeredScheme 3 2 1 (1 / 10) (1 / 5) unitLaplace).withDecoder 0 0` jointly satisfies
zero-mean, finite second moments, positive-definite privacy and accuracy noise covariances, the
main SNR converse bound, `2`-node `ε`-DP (both scalar and `2 × 2` matrix), and the exact `L = 2`
matrix LMSE identity on i.i.d. Rademacher `2 × 2` matrices. -/
theorem nonvacuity_achievability_and_converse :
    ∃ (C : CodingScheme 3) (ε : ℝ)
      (μA : Measure (Matrix (Fin 2) (Fin 2) ℝ)) (μB : Measure (Matrix (Fin 2) (Fin 2) ℝ)),
      0 < ε ∧ C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧
      (∀ T : Finset (Fin 3), T.card = 2 →
        (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) ∧
      (C.accNoiseCov 1).PosDef ∧
      C.accSNR 1 ≤ 2 * C.privSNR 2 1 + C.privSNR 2 1 ^ 2 ∧
      IsTNodeDP C 2 ε ∧
      IsMatrixTNodeDP (C.matrixExtension 2 2 2) 2 ε ∧
      IsMatrixInputPair 2 2 2 1 μA μB ∧
      (C.matrixExtension 2 2 2).matrixLMSE μA μB =
        (2 : ℝ) *
          sSup { v : ℝ | ∃ νA νB, IsInputDist 1 νA ∧ IsInputDist 1 νB ∧ v = C.lmse νA νB } := by
  let C₀ : CodingScheme 3 := layeredScheme 3 2 1 (1 / 10) (1 / 5) unitLaplace
  let C : CodingScheme 3 := C₀.withDecoder 0 0
  have ht : 0 < (2 : ℕ) := by norm_num
  have htN : (2 : ℕ) < 3 := by norm_num
  have hZm : C.IsZeroMean := by
    rw [show C.IsZeroMean = C₀.IsZeroMean by simp [C]]
    exact layeredScheme_isZeroMean (N := 3) (t := 2) (x := 1) (α₁ := 1 / 10)
      (α₂ := 1 / 5) memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
  have hSm : C.HasFiniteSecondMoment := by
    rw [show C.HasFiniteSecondMoment = C₀.HasFiniteSecondMoment by simp [C]]
    exact layeredScheme_hasFiniteSecondMoment (N := 3) (t := 2) (x := 1) (α₁ := 1 / 10)
      (α₂ := 1 / 5) memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
  have hPos (T : Finset (Fin 3)) (hT : T.card = 2) :
      (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef := by
    rw [show C.subNoiseCovR T = C₀.subNoiseCovR T by ext i j; simp [C],
      show C.subNoiseCovS T = C₀.subNoiseCovS T by ext i j; simp [C]]
    exact ⟨layeredScheme_posDef_subNoiseCovR ht htN zero_lt_one (by norm_num) (by norm_num)
        memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace hT,
      layeredScheme_posDef_subNoiseCovS ht htN zero_lt_one (by norm_num) (by norm_num)
        memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace hT⟩
  have hAcc : (C.accNoiseCov 1).PosDef := by
    rw [show C.accNoiseCov 1 = C₀.accNoiseCov 1 by ext i j; simp [C]]
    exact layeredScheme_posDef_accNoiseCov ht htN zero_lt_one (by norm_num) (by norm_num)
      zero_lt_one memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
  have hDP1 : IsSingleNodeDP (Real.sqrt 2) (unitLaplace.map fun r : ℝ ↦ (1 : ℝ) * r) := by
    rw [show unitLaplace.map (fun r : ℝ ↦ (1 : ℝ) * r) = unitLaplace by
      simp only [one_mul]; exact Measure.map_id, isSingleNodeDP_iff]
    refine ⟨Real.sqrt_nonneg 2, inferInstance, fun x₀ x₁ hx ↦ ?_⟩
    have hshift (x : ℝ) : unitLaplace.map (fun r ↦ x + r) =
        TauCeti.Probability.laplaceMeasure (0 + x) (1 / Real.sqrt 2) := by
      rw [unitLaplace_def, show (fun r : ℝ ↦ x + r) = fun r ↦ r + x by funext r; ring]
      exact TauCeti.Probability.laplaceMeasure_map_add_const _ _ _
    rw [hshift x₀, hshift x₁]
    refine (InformationTheory.isApproxIndistinguishable_laplaceMeasure
      (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) _ _).mono ?_ le_rfl
    rw [show (0 + x₀) - (0 + x₁) = x₀ - x₁ by ring, div_div_eq_mul_div, div_one]
    calc |x₀ - x₁| * Real.sqrt 2 ≤ 1 * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := one_mul _
  let ε : ℝ := max 1 (Real.sqrt 2 + Real.sqrt 2 * ((1 / 10 : ℝ) / ((1 / 5 : ℝ) * 1)) * dpConst ht)
  have hDP : IsTNodeDP C 2 ε := by
    rw [show IsTNodeDP C 2 ε ↔ IsTNodeDP C₀ 2 ε by simp [C]]
    exact layeredScheme_isTNodeDP ht htN (x := 1) (α₁ := 1 / 10) (α₂ := 1 / 5)
      zero_lt_one (by norm_num) (by norm_num) (Real.sqrt_nonneg 2) hDP1 (le_max_right _ _)
  have hPair := isMatrixInputPair_rademacher 2 2 2
  have hVar := (rademacherMatrixMeasure_props 2 2).2.2.2.1
  exact ⟨C, ε, rademacherMatrixMeasure 2 2, rademacherMatrixMeasure 2 2,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hZm, hSm, hPos, hAcc,
    C.thm_main_converse hSm (by norm_num) (by norm_num) zero_lt_one hAcc hPos, hDP,
    (thm_matrix_dp_iff (C := C) (M := 2) (L := 2) (K := 2)
      (by norm_num) (by norm_num) (by norm_num) 2 ε).mp hDP,
    hPair, thm_matrix_lmse_eq_of_var_eq (M := 2) (L := 2) (K := 2) hZm hSm
      (CodingScheme.withDecoder_w₀ C₀ 0 0) (by norm_num) (by norm_num) zero_le_one hPair hVar hVar⟩

/-- **Joint non-vacuity witness for Remark 1 (real-valued BGW at `N = 5, t = 2`)**:
exhibits a concrete `5`-node, `2`-colluding-node BGW coding scheme jointly satisfying zero-mean,
finite second moments, `2`-node `1`-DP, positive-definite privacy covariances, `privSNR 2 1 < 1/10`,
and exact zero LMSE over all `IsInputDist 1` input pairs. -/
theorem nonvacuity_bgw_remark1 :
    ∃ C : CodingScheme 5, C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧ IsTNodeDP C 2 1 ∧
      (∀ T : Finset (Fin 5), T.card = 2 →
        (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) ∧
      C.privSNR 2 1 < 1 / 10 ∧
      ∀ μA μB : Measure ℝ, IsInputDist 1 μA → IsInputDist 1 μB → C.lmse μA μB = 0 :=
  remark1_real_bgw (N := 5) (t := 2) (by norm_num) (by norm_num) zero_lt_one zero_lt_one
    (by norm_num)

/-- **Joint non-vacuity witness for Appendix C BGW finite-precision bounds (`N = 5, t = 2`)**:
exhibits a `5`-node zero-mean finite-second-moment coding scheme with exact zero infinite-precision
LMSE across all `IsInputDist 1` input pairs (including `gaussianReal 0 1`), inhabiting the
hypotheses of `exactScheme_precision_achievability`, `bgw_precision_lower_bound`, and
`bgw_precision_lower_bound_tendsto`. -/
theorem nonvacuity_bgw_precision :
    ∃ C : CodingScheme 5, C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧
      (∀ μA μB : Measure ℝ, IsInputDist 1 μA → IsInputDist 1 μB → C.lmse μA μB = 0) ∧
      C.lmse (gaussianReal 0 1) (gaussianReal 0 1) = 0 := by
  obtain ⟨C, hZm, hSm, _, _, _, hexact⟩ :=
    remark1_real_bgw (N := 5) (t := 2) (ε := 1) (η := 1) (δ := 1)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
  exact ⟨C, hZm, hSm, hexact,
    hexact _ _ isInputDist_gaussianReal_zero_one isInputDist_gaussianReal_zero_one⟩

end NonVacuity

end Papers.arxiv_2309_16105
