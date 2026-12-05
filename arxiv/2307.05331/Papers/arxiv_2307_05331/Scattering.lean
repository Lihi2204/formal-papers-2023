module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC-type
   imaging for anomaly detection without background information", arXiv:2307.05331 (v1),
   https://arxiv.org/abs/2307.05331v1, DOI: https://doi.org/10.1016/j.camwa.2024.08.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05331.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Sqrt

/-!
# Scattering Parameter Reduction, Far-Field Asymptotics, and Gram/SVD Structure

This module formalizes the geometric, integral-equation, far-field asymptotic, and rank-1
Gram/SVD eigenstructure results from Sections 2 and 3 of Won-Kwang Park, *Application of
MUSIC-type imaging for anomaly detection without background information* (`arXiv:2307.05331v1`).

## Main results

- Geometry and normalized array vectors: `norm_unitDir`, `inner_unitDir`,
  `norm_circularAntennaPos`, `antennaDirection_circularAntennaPos`, `norm_asympTestVector`,
  `norm_signalPhaseVector`, `norm_unitPhaseVector`.
- Scattering parameter integral reduction and Born approximation:
  `scatteringParameterIntegral_piecewise`, `scatteringParameterIntegral_eq_born`,
  `norm_scatteringParameterIntegral_sub_born_le`.
- Far-field Hankel asymptotics and phase-invariance:
  `exists_norm_incidentGreen_sub_asymp_le`, `exists_norm_unitTestVector_sub_asymp_le`,
  `scatteringParameterBorn_asymp_coeff`, `exists_entry_norm_scatteringMatrix_sub_phase_le`.
- Gram matrix factorization and exact rank-1 SVD linkage for the normalized phase matrix:
  `phaseScatteringMatrix_mul_conjTranspose`, `applyMatrix_phaseGram`,
  `gramNoiseOperator_phaseScatteringMatrix_eq`, `singularValues_phaseScatteringMatrix_zero`,
  `singularValues_phaseScatteringMatrix_of_pos`,
  `exists_leftSingularVector_phaseScatteringMatrix_zero`,
  `svdNoiseProjector_leftSingularVector_phaseScatteringMatrix`.

## Source correspondence

- `MUSIC.tex`: Section 2 (–
  ) and Section 3 (,
  , and proof of Theorem , L268–314).

## Formalization Notes

None in this module; `singularValues_phaseScatteringMatrix_zero` and
`singularValues_phaseScatteringMatrix_of_pos` provide the spectral input for the SVD-vs-Gram
distinction proved in `Papers/arxiv_2307_05331/Structure.lean` and logged in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_05331

open Complex Real Matrix MeasureTheory
open scoped BigOperators

/-! ### Geometry, contrast, and normalized array vector APIs -/

/-- Unit direction vector `(cos θ, sin θ)` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  have hsq : ‖unitDir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, unitDir_zero, unitDir_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitDir θ)]

/-- Inner product of two polar unit vectors `unitDir θ` and `unitDir φ` is `cos (θ - φ)`. -/
@[simp]
theorem inner_unitDir (θ φ : ℝ) : inner ℝ (unitDir θ) (unitDir φ) = Real.cos (θ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, unitDir_zero, unitDir_one]
  rw [Real.cos_sub]; ring

/-- Every element on the circular array of radius `R ≥ 0` lies at distance `R`. -/
theorem norm_circularAntennaPos {R : ℝ} (hR : 0 ≤ R) {N : ℕ} (n : Fin N) :
    ‖circularAntennaPos R N n‖ = R := by
  rw [circularAntennaPos_def, norm_smul, Real.norm_of_nonneg hR, norm_unitDir, mul_one]

/-- Radial antenna direction recovers `θ` from `R • θ` when `R > 0` and `‖θ‖ = 1`. -/
theorem antennaDirection_smul_unitDir {R : ℝ} (hR : 0 < R) (θ : PlaneVec) (hθ : ‖θ‖ = 1) :
    antennaDirection (R • θ) = θ := by
  rw [antennaDirection_def, norm_smul, Real.norm_of_nonneg hR.le, hθ, mul_one, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

/-- Radial direction of the `n`-th circular array antenna `circularAntennaPos R N n`. -/
theorem antennaDirection_circularAntennaPos {R : ℝ} (hR : 0 < R) {N : ℕ} (n : Fin N) :
    antennaDirection (circularAntennaPos R N n) =
      unitDir (2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
  rw [circularAntennaPos_def]; exact antennaDirection_smul_unitDir hR _ (norm_unitDir _)

/-- Inside the anomaly `D`, the piecewise contrast equals `anomalyContrast`. -/
@[simp]
theorem contrastFunction_piecewise_of_mem (ω ε_b σ_b ε_star σ_star : ℝ)
    {D : Set PlaneVec} {r : PlaneVec} (hr : r ∈ D) :
    contrastFunction ω ε_b σ_b (piecewisePermittivity D ε_star ε_b)
      (piecewiseConductivity D σ_star σ_b) r = anomalyContrast ω ε_b σ_b ε_star σ_star := by
  rw [contrastFunction_def, anomalyContrast_def, piecewisePermittivity_of_mem hr,
    piecewiseConductivity_of_mem hr]

/-- Outside the anomaly `D`, the piecewise contrast vanishes. -/
@[simp]
theorem contrastFunction_piecewise_of_notMem (ω ε_b σ_b ε_star σ_star : ℝ)
    {D : Set PlaneVec} {r : PlaneVec} (hr : r ∉ D) :
    contrastFunction ω ε_b σ_b (piecewisePermittivity D ε_star ε_b)
      (piecewiseConductivity D σ_star σ_b) r = 0 := by
  rw [contrastFunction_def, piecewisePermittivity_of_notMem hr,
    piecewiseConductivity_of_notMem hr]; simp

/-- The asymptotic test vector equals `N^{-1/2}` times `signalPhaseVector`. -/
theorem asympTestVector_eq_smul_signalPhaseVector {N : ℕ} (k : ℂ) (θ : Fin N → PlaneVec)
    (r : PlaneVec) :
    asympTestVector k θ r = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector k θ r := by
  ext n; simp [asympTestVector_apply, signalPhaseVector_apply]

private lemma norm_cexp_I_mul_ofReal_mul (k x : ℝ) :
    ‖Complex.exp (I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show I * (k : ℂ) * (x : ℂ) = I * ((k * x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (k * x)

/-- Norm of `signalPhaseVector` for real wavenumber `k` equals `√N`. -/
@[simp]
theorem norm_signalPhaseVector {N : ℕ} (k : ℝ) (θ : Fin N → PlaneVec) (r : PlaneVec) :
    ‖signalPhaseVector (k : ℂ) θ r‖ = Real.sqrt N := by
  have hsq : ‖signalPhaseVector (k : ℂ) θ r‖ ^ 2 = N := by
    rw [EuclideanSpace.norm_sq_eq]; simp [signalPhaseVector_apply, norm_cexp_I_mul_ofReal_mul]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Scaled phase vector `N^{-1/2} • signalPhaseVector` is a unit vector for `N ≥ 1`. -/
@[simp]
theorem norm_unitPhaseVector {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → PlaneVec)
    (r : PlaneVec) :
    ‖((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k : ℂ) θ r‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_signalPhaseVector]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'

/-- Asymptotic test vector `asympTestVector` has unit norm for `N ≥ 1`. -/
@[simp]
theorem norm_asympTestVector {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → PlaneVec)
    (r : PlaneVec) : ‖asympTestVector (k : ℂ) θ r‖ = 1 := by
  rw [asympTestVector_eq_smul_signalPhaseVector, norm_unitPhaseVector hN]

/-! ### Scattering parameter integral reduction and Born approximation -/

/-- Support restriction of the scattering parameter integral
for piecewise constant permittivity and conductivity on `D ⊆ Ω`. -/
theorem scatteringParameterIntegral_piecewise
    {Ω D : Set PlaneVec} (hDΩ : D ⊆ Ω) (hDm : MeasurableSet D)
    (k_b : ℂ) (ω μ_b ε_b σ_b ε_star σ_star : ℝ) (eIncDotETot : PlaneVec → ℂ) :
    scatteringParameterIntegral Ω k_b ω μ_b ε_b σ_b
      (piecewisePermittivity D ε_star ε_b) (piecewiseConductivity D σ_star σ_b) eIncDotETot =
      (I * k_b ^ 2 / (4 * (ω : ℂ) * (μ_b : ℂ))) *
        anomalyContrast ω ε_b σ_b ε_star σ_star * ∫ r' in D, eIncDotETot r' := by
  rw [scatteringParameterIntegral_def]
  have hind : (fun r' ↦ contrastFunction ω ε_b σ_b
        (piecewisePermittivity D ε_star ε_b) (piecewiseConductivity D σ_star σ_b) r' *
        eIncDotETot r') =
      D.indicator (fun r' ↦ anomalyContrast ω ε_b σ_b ε_star σ_star * eIncDotETot r') := by
    ext r'; by_cases hr : r' ∈ D <;> simp [hr]
  rw [hind, setIntegral_indicator hDm, Set.inter_eq_self_of_subset_right hDΩ,
    MeasureTheory.integral_const_mul]; ring

/-- Exact Born-approximation reduction on a circular anomaly
`D = Metric.ball r_star α` when `eIncDotETot` equals the center value on `D`. -/
theorem scatteringParameterIntegral_eq_born
    {Ω : Set PlaneVec} {r_star a_m a_n : PlaneVec} {α : ℝ} (hα : 0 ≤ α)
    (hDΩ : Metric.ball r_star α ⊆ Ω) (k_b : ℂ) (ω μ_b ε_b σ_b ε_star σ_star : ℝ)
    {eIncDotETot : PlaneVec → ℂ}
    (he : ∀ r' ∈ Metric.ball r_star α,
      eIncDotETot r' = incidentGreen k_b a_m r_star * incidentGreen k_b a_n r_star) :
    scatteringParameterIntegral Ω k_b ω μ_b ε_b σ_b
      (piecewisePermittivity (Metric.ball r_star α) ε_star ε_b)
      (piecewiseConductivity (Metric.ball r_star α) σ_star σ_b) eIncDotETot =
      scatteringParameterBorn k_b ω μ_b ε_b σ_b ε_star σ_star α a_m a_n r_star := by
  rw [scatteringParameterIntegral_piecewise hDΩ measurableSet_ball,
    setIntegral_congr_fun measurableSet_ball he, setIntegral_const, Measure.real_def,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal Real.pi_nonneg,
    Complex.real_smul, scatteringParameterBorn_def]
  push_cast; ring

/-- Quantitative mean-value approximation error bound between `scatteringParameterIntegral`
and `scatteringParameterBorn` on a disk `Metric.ball r_star α`. -/
theorem norm_scatteringParameterIntegral_sub_born_le
    {Ω : Set PlaneVec} {r_star a_m a_n : PlaneVec} {α δ : ℝ} (hα : 0 < α)
    (hDΩ : Metric.ball r_star α ⊆ Ω) (k_b : ℂ) (ω μ_b ε_b σ_b ε_star σ_star : ℝ)
    {eIncDotETot : PlaneVec → ℂ} (hint : IntegrableOn eIncDotETot (Metric.ball r_star α))
    (hδ : ∀ r' ∈ Metric.ball r_star α,
      ‖eIncDotETot r' - incidentGreen k_b a_m r_star * incidentGreen k_b a_n r_star‖ ≤ δ) :
    ‖scatteringParameterIntegral Ω k_b ω μ_b ε_b σ_b
        (piecewisePermittivity (Metric.ball r_star α) ε_star ε_b)
        (piecewiseConductivity (Metric.ball r_star α) σ_star σ_b) eIncDotETot -
        scatteringParameterBorn k_b ω μ_b ε_b σ_b ε_star σ_star α a_m a_n r_star‖ ≤
      ‖(I * k_b ^ 2 / (4 * (ω : ℂ) * (μ_b : ℂ))) *
          anomalyContrast ω ε_b σ_b ε_star σ_star‖ * (Real.pi * α ^ 2 * δ) := by
  let c₀ : ℂ := incidentGreen k_b a_m r_star * incidentGreen k_b a_n r_star
  let D := Metric.ball r_star α
  have hborn : scatteringParameterBorn k_b ω μ_b ε_b σ_b ε_star σ_star α a_m a_n r_star =
      scatteringParameterIntegral Ω k_b ω μ_b ε_b σ_b
        (piecewisePermittivity D ε_star ε_b) (piecewiseConductivity D σ_star σ_b) (fun _ ↦ c₀) :=
    (scatteringParameterIntegral_eq_born hα.le hDΩ k_b ω μ_b ε_b σ_b ε_star σ_star
      (fun _ _ ↦ rfl)).symm
  rw [hborn, scatteringParameterIntegral_piecewise hDΩ measurableSet_ball,
    scatteringParameterIntegral_piecewise hDΩ measurableSet_ball, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hvol : volume D < ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hconst : IntegrableOn (fun _ : PlaneVec ↦ c₀) D := integrableOn_const hvol.ne
  rw [← integral_sub hint hconst]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on (hint.sub hconst).norm (integrableOn_const hvol.ne)
    measurableSet_ball hδ).trans_eq ?_
  rw [setIntegral_const, Measure.real_def, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hα.le,
    ENNReal.toReal_ofReal Real.pi_nonneg, smul_eq_mul]; ring

/-! ### Far-field Hankel asymptotics and phase invariance -/

private lemma complex_sqrt_k_pi_R {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) :
    Complex.sqrt ((k : ℂ) * (Real.pi : ℂ) * (R : ℂ)) = (Real.sqrt (k * Real.pi * R) : ℂ) := by
  have hx : 0 ≤ k * Real.pi * R := by positivity
  rw [show (k : ℂ) * (Real.pi : ℂ) * (R : ℂ) = ((k * Real.pi * R : ℝ) : ℂ) by push_cast; ring]
  have hsq :
      Complex.sqrt ((k * Real.pi * R : ℝ) : ℂ) ^ 2 = (Real.sqrt (k * Real.pi * R) : ℂ) ^ 2 := by
    rw [Complex.sq_sqrt]; exact_mod_cast (Real.sq_sqrt hx).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hre : 0 ≤ (Complex.sqrt ((k * Real.pi * R : ℝ) : ℂ)).re := Complex.sqrt_re_nonneg _
    rw [h, Complex.neg_re, Complex.ofReal_re] at hre
    have h0 : Real.sqrt (k * Real.pi * R) = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg _)
    rw [h, h0]; norm_num

private lemma incidentGreenAsymp_smul_unitDir {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {θ r : PlaneVec} (hθ : ‖θ‖ = 1) :
    incidentGreenAsymp (k : ℂ) (R • θ) r =
      (((-1 + I) * Complex.exp (-I * ((k * R : ℝ) : ℂ))) /
          (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
        Complex.exp (I * ((k * inner ℝ θ r : ℝ) : ℂ)) := by
  rw [incidentGreenAsymp_def, norm_smul, Real.norm_of_nonneg hR.le, hθ, mul_one,
    antennaDirection_smul_unitDir hR θ hθ, complex_sqrt_k_pi_R hk.le hR.le]
  rw [show -I * (k : ℂ) * (R : ℂ) = -I * ((k * R : ℝ) : ℂ) by push_cast; ring,
    show I * (k : ℂ) * (inner ℝ θ r : ℂ) = I * ((k * inner ℝ θ r : ℝ) : ℂ) by push_cast; ring]

private lemma norm_neg_one_add_I : ‖(-1 + I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

private lemma norm_asympAmp {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    ‖((-1 + I) * Complex.exp (-I * (k : ℂ) * (R : ℂ))) /
        (4 * Complex.sqrt ((k : ℂ) * (Real.pi : ℂ) * (R : ℂ)))‖ =
      Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi)) * R ^ (-(1 / 2 : ℝ)) := by
  rw [complex_sqrt_k_pi_R hk.le hR.le, norm_div, norm_mul, norm_neg_one_add_I,
    show -I * (k : ℂ) * (R : ℂ) = I * ((-(k * R) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ k * Real.pi),
    Real.sqrt_eq_rpow R, Real.rpow_neg hR.le]
  ring

/-- Far-field asymptotic approximation of `incidentGreen`
with uniform `O(R^{-3/2})` error on `‖r‖ ≤ rMax`. -/
theorem exists_norm_incidentGreen_sub_asymp_le {k rMax : ℝ} (hk : 0 < k) (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R → ∀ θ r : PlaneVec,
      ‖θ‖ = 1 → ‖r‖ ≤ rMax →
      ‖incidentGreen (k : ℂ) (R • θ) r - incidentGreenAsymp (k : ℂ) (R • θ) r‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    Complex.exists_norm_quarter_I_mul_hankelH2_zero_norm_sub_le hk hr
  refine ⟨max R₀ (2 * rMax + 1), le_max_of_le_left hR₀, C, hC, fun R hR θ r hθ hrm ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [(le_max_left R₀ (2 * rMax + 1)).trans hR]
  have hne : R • θ ≠ r := by
    intro heq; have htri := norm_sub_norm_le (R • θ) r
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hθ, mul_one, heq, sub_self, norm_zero] at htri
    linarith [(le_max_right R₀ (2 * rMax + 1)).trans hR]
  rw [incidentGreen_of_ne (k : ℂ) hne, incidentGreenAsymp_smul_unitDir hk hR_pos hθ,
    show (k : ℂ) * (‖R • θ - r‖ : ℂ) = ((k * ‖R • θ - r‖ : ℝ) : ℂ) by push_cast; rfl,
    div_mul_eq_mul_div, mul_div_right_comm]
  convert hbd R ((le_max_left R₀ _).trans hR) θ r hθ hrm using 3; ring

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E} (hg : g ≠ 0) (hfg : ‖f - g‖ < ‖g‖) :
    ‖‖f‖⁻¹ • f - ‖g‖⁻¹ • g‖ ≤ 2 * ‖f - g‖ / ‖g‖ := by
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hfpos : 0 < ‖f‖ := by have := norm_sub_norm_le g f; rw [norm_sub_rev] at this; linarith
  have hid : ‖f‖⁻¹ • f - ‖g‖⁻¹ • g = ‖g‖⁻¹ • (f - g) + (‖f‖⁻¹ - ‖g‖⁻¹) • f := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖g‖⁻¹ • (f - g)‖ = ‖f - g‖ / ‖g‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgpos.le), inv_mul_eq_div]
  have h2 : ‖(‖f‖⁻¹ - ‖g‖⁻¹) • f‖ ≤ ‖f - g‖ / ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, inv_sub_inv hgpos.ne' hfpos.ne', abs_div,
      abs_of_pos (mul_pos hgpos hfpos), show |‖f‖ - ‖g‖| / (‖g‖ * ‖f‖) * ‖f‖ =
        |‖f‖ - ‖g‖| / ‖g‖ by field_simp [hgpos.ne', hfpos.ne']]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le f g) hgpos.le
  calc ‖‖f‖⁻¹ • f - ‖g‖⁻¹ • g‖
      ≤ ‖‖g‖⁻¹ • (f - g)‖ + ‖(‖f‖⁻¹ - ‖g‖⁻¹) • f‖ := hid ▸ norm_add_le _ _
    _ ≤ ‖f - g‖ / ‖g‖ + ‖f - g‖ / ‖g‖ := add_le_add h1.le h2
    _ = 2 * ‖f - g‖ / ‖g‖ := by ring

/-- Far-field convergence of `unitTestVector` to `asympTestVector`
up to the unit global phase `((-1 + i) / √2) e^{-i k R}`, with `O(R⁻¹)` error. -/
theorem exists_norm_unitTestVector_sub_asymp_le {N : ℕ} (hN : 1 ≤ N) {k rMax : ℝ}
    (hk : 0 < k) (hr : 0 ≤ rMax) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R → ∀ (θ : Fin N → PlaneVec) (r : PlaneVec),
      (∀ n, ‖θ n‖ = 1) → ‖r‖ ≤ rMax →
      ‖unitTestVector (k : ℂ) (fun n ↦ R • θ n) r -
          (((-1 + I) / (Real.sqrt 2 : ℂ)) *
            Complex.exp (-I * ((k * R : ℝ) : ℂ))) • asympTestVector (k : ℂ) θ r‖ ≤
        C * R ^ (-1 : ℝ) := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hbd⟩ := exists_norm_incidentGreen_sub_asymp_le hk hr
  let s₀ : ℝ := Real.sqrt (N : ℝ) * Real.sqrt 2 / (4 * Real.sqrt (k * Real.pi))
  have hs₀ : 0 < s₀ := by positivity
  refine ⟨max R₁ (4 * Real.sqrt (N : ℝ) * C₁ / s₀ + 1), le_max_of_le_left hR₁,
    2 * Real.sqrt (N : ℝ) * C₁ / s₀, by positivity, fun R hR θ r hθ hrm ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [hR₁.trans ((le_max_left _ _).trans hR)]
  let ph : ℂ := ((-1 + I) / (Real.sqrt 2 : ℂ)) * Complex.exp (-I * ((k * R : ℝ) : ℂ))
  have hph : ‖ph‖ = 1 := by
    rw [norm_mul, norm_div, norm_neg_one_add_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_self (Real.sqrt_pos.mpr two_pos).ne',
      show -I * ((k * R : ℝ) : ℂ) = I * ((-(k * R) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  let amp : ℝ := s₀ / Real.sqrt R
  have hamp_pos : 0 < amp := div_pos hs₀ (Real.sqrt_pos.mpr hR_pos)
  let g : EuclideanSpace ℂ (Fin N) := (amp : ℂ) • (ph • asympTestVector (k : ℂ) θ r)
  have hg_norm : ‖g‖ = amp := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hamp_pos.le, norm_smul, hph,
      norm_asympTestVector hN, mul_one, mul_one]
  have hg_unit : ‖g‖⁻¹ • g = ph • asympTestVector (k : ℂ) θ r := by
    dsimp only [g]
    rw [hg_norm, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hamp_pos.ne', Complex.ofReal_one, one_smul]
  have hcoord : ∀ n : Fin N,
      rawTestVector (k : ℂ) (fun m ↦ R • θ m) r n - g n =
        incidentGreen (k : ℂ) (R • θ n) r - incidentGreenAsymp (k : ℂ) (R • θ n) r := by
    intro n
    rw [rawTestVector_apply, incidentGreenAsymp_smul_unitDir hk hR_pos (hθ n)]
    dsimp only [g, ph, amp, s₀]
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, asympTestVector_apply]
    have hsqN : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hsqk : (Real.sqrt (k * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqR : (Real.sqrt R : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR_pos).ne'
    have hsqrt_kR : (Real.sqrt (k * Real.pi * R) : ℂ) =
        (Real.sqrt (k * Real.pi) : ℂ) * (Real.sqrt R : ℂ) := by
      exact_mod_cast Real.sqrt_mul (by positivity : 0 ≤ k * Real.pi) R
    rw [hsqrt_kR, show I * (k : ℂ) * (inner ℝ (θ n) r : ℂ) =
      I * ((k * inner ℝ (θ n) r : ℝ) : ℂ) by push_cast; ring]
    push_cast; field_simp [hsqN, hsq2, hsqk, hsqR]
  have hdiff : ‖rawTestVector (k : ℂ) (fun n ↦ R • θ n) r - g‖ ≤
      Real.sqrt N * C₁ * R ^ (-(3 / 2 : ℝ)) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ n : Fin N, ‖(rawTestVector (k : ℂ) (fun m ↦ R • θ m) r - g) n‖ ^ 2
        ≤ ∑ _n : Fin N, (C₁ * R ^ (-(3 / 2 : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [PiLp.sub_apply, hcoord n]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (hbd R ((le_max_left _ _).trans hR) (θ n) r (hθ n) hrm) 2
      _ = (Real.sqrt N * C₁ * R ^ (-(3 / 2 : ℝ))) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_assoc]
  have hrpow : R ^ (-(3 / 2 : ℝ)) = R ^ (-1 : ℝ) * (Real.sqrt R)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]; norm_num
  have hlt : ‖rawTestVector (k : ℂ) (fun n ↦ R • θ n) r - g‖ < ‖g‖ := by
    have h2 : 4 * Real.sqrt N * C₁ / s₀ + 1 ≤ R := (le_max_right _ _).trans hR
    have hlt1 : Real.sqrt N * C₁ * R⁻¹ < s₀ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos]
      have : 4 * Real.sqrt N * C₁ < s₀ * R :=
        ((div_lt_iff₀ hs₀).mp (by linarith)).trans_eq (mul_comm _ _)
      linarith [mul_nonneg (Real.sqrt_nonneg N) hC₁]
    refine hdiff.trans_lt ?_
    rw [hg_norm, hrpow, Real.rpow_neg_one, ← mul_assoc]
    simpa [amp, div_eq_mul_inv] using
      mul_lt_mul_of_pos_right hlt1 (inv_pos.mpr (Real.sqrt_pos.mpr hR_pos))
  rw [unitTestVector_def, ← hg_unit]
  refine (norm_unit_sub_unit_le (norm_ne_zero_iff.mp (hg_norm ▸ hamp_pos.ne')) hlt).trans ?_
  rw [hg_norm]
  calc 2 * ‖rawTestVector (k : ℂ) (fun n ↦ R • θ n) r - g‖ / amp
      ≤ 2 * (Real.sqrt N * C₁ * R ^ (-(3 / 2 : ℝ))) / amp :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff zero_le_two) hamp_pos.le
    _ = (2 * Real.sqrt N * C₁ / s₀) * R ^ (-1 : ℝ) := by
        rw [hrpow, Real.rpow_neg_one]; simp only [amp]
        field_simp [hs₀.ne', (Real.sqrt_pos.mpr hR_pos).ne']

/-- Scalar equivariance of `svdNoiseProjector`. -/
@[simp]
theorem svdNoiseProjector_smul {N : ℕ} (u₁ : EuclideanSpace ℂ (Fin N)) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    svdNoiseProjector u₁ (c • w) = c • svdNoiseProjector u₁ w := by
  simp [svdNoiseProjector_def, inner_smul_right, smul_sub, smul_smul]

/-- Scalar equivariance of `gramNoiseOperator`. -/
@[simp]
theorem gramNoiseOperator_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    gramNoiseOperator M (c • w) = c • gramNoiseOperator M w := by
  simp only [gramNoiseOperator_def, applyMatrix_def, WithLp.ofLp_smul, mulVec_smul]
  have htoLp : WithLp.toLp 2 (c • ((M * Mᴴ) *ᵥ w.ofLp)) =
      c • WithLp.toLp 2 ((M * Mᴴ) *ᵥ w.ofLp) := rfl
  rw [htoLp, smul_sub, smul_comm]

/-- Any `ℂ`-linear noise operator gives a phase-invariant `imagingFunction`. -/
theorem imagingFunction_linearMap_smul {N : ℕ}
    (P : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))
    {c : ℂ} (hc : ‖c‖ = 1) (w : EuclideanSpace ℂ (Fin N)) :
    imagingFunction P (c • w) = imagingFunction P w := by
  rw [imagingFunction_def, imagingFunction_def, map_smul, norm_smul, hc, one_mul]

/-- Unit complex phase factors leave `imagingFunction (svdNoiseProjector u₁)` invariant. -/
theorem imagingFunction_svdNoiseProjector_smul {N : ℕ} (u₁ : EuclideanSpace ℂ (Fin N))
    {c : ℂ} (hc : ‖c‖ = 1) (w : EuclideanSpace ℂ (Fin N)) :
    imagingFunction (svdNoiseProjector u₁) (c • w) =
      imagingFunction (svdNoiseProjector u₁) w := by
  rw [imagingFunction_def, imagingFunction_def, svdNoiseProjector_smul, norm_smul, hc, one_mul]

/-- Unit complex phase factors leave `imagingFunction (gramNoiseOperator M)` invariant. -/
theorem imagingFunction_gramNoiseOperator_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (w : EuclideanSpace ℂ (Fin N)) :
    imagingFunction (gramNoiseOperator M) (c • w) =
      imagingFunction (gramNoiseOperator M) w := by
  rw [imagingFunction_def, imagingFunction_def, gramNoiseOperator_smul, norm_smul, hc, one_mul]

/-- Algebraic simplification of the far-field Born coefficient. -/
theorem scatteringParameterBorn_asymp_coeff {k_b R ω μ_b : ℝ} (hk : 0 < k_b) (hR : 0 < R)
    (hω : ω ≠ 0) (hμ : μ_b ≠ 0) (α : ℝ) :
    (I * (α : ℂ) ^ 2 * (k_b : ℂ) ^ 2 * (Real.pi : ℂ) / (4 * (ω : ℂ) * (μ_b : ℂ))) *
        (((-1 + I) * Complex.exp (-I * (k_b : ℂ) * (R : ℂ))) /
          (4 * Complex.sqrt ((k_b : ℂ) * (Real.pi : ℂ) * (R : ℂ)))) ^ 2 =
      (α : ℂ) ^ 2 * (k_b : ℂ) * Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
        (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ)) := by
  have hne_k : (k_b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hne_R : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hne_ω : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hne_μ : (μ_b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hne_pi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : Complex.sqrt ((k_b : ℂ) * (Real.pi : ℂ) * (R : ℂ)) ^ 2 =
      (k_b : ℂ) * (Real.pi : ℂ) * (R : ℂ) := Complex.sq_sqrt _
  have hsqrt_ne : Complex.sqrt ((k_b : ℂ) * (Real.pi : ℂ) * (R : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsqrt
    exact mul_ne_zero (mul_ne_zero hne_k hne_pi) hne_R hsqrt.symm
  have hexp : Complex.exp (-I * (k_b : ℂ) * (R : ℂ)) ^ 2 =
      Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have hI : (-1 + I : ℂ) ^ 2 = -2 * I := by linear_combination I_sq
  rw [div_pow, mul_pow, mul_pow, hI, hexp, hsqrt]
  field_simp [hne_k, hne_R, hne_ω, hne_μ, hne_pi, hsqrt_ne]
  simp only [I_sq]; ring

/-- Far-field entrywise approximation of the Born scattering matrix `K` by a scalar multiple
of `phaseScatteringMatrix` with `O(R^{-2})` error (`MUSIC.tex:276-281`). -/
theorem exists_entry_norm_scatteringMatrix_sub_phase_le {k_b rMax ω μ_b : ℝ}
    (hk : 0 < k_b) (hr : 0 ≤ rMax) (hω : ω ≠ 0) (hμ : μ_b ≠ 0)
    (ε_b σ_b ε_star σ_star α : ℝ) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ R : ℝ, R₀ ≤ R →
      ∀ {N : ℕ} (θ : Fin N → PlaneVec) (r_star : PlaneVec),
        (∀ n, ‖θ n‖ = 1) → ‖r_star‖ ≤ rMax →
        ∀ n m : Fin N,
          ‖scatteringMatrix (fun i j ↦
                scatteringParameterBorn (k_b : ℂ) ω μ_b ε_b σ_b ε_star σ_star α
                  (R • θ j) (R • θ i) r_star) n m -
              ((((α : ℂ) ^ 2 * (k_b : ℂ) *
                    Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
                  (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ))) *
                anomalyContrast ω ε_b σ_b ε_star σ_star) •
                phaseScatteringMatrix (k_b : ℂ) θ r_star) n m‖ ≤
            C * R ^ (-2 : ℝ) := by
  obtain ⟨R₀, hR₀, C₁, hC₁, hbd⟩ := exists_norm_incidentGreen_sub_asymp_le hk hr
  let K0 : ℝ := ‖(I * (α : ℂ) ^ 2 * (k_b : ℂ) ^ 2 * (Real.pi : ℂ) /
      (4 * (ω : ℂ) * (μ_b : ℂ))) * anomalyContrast ω ε_b σ_b ε_star σ_star‖
  let KA : ℝ := Real.sqrt 2 / (4 * Real.sqrt (k_b * Real.pi))
  refine ⟨R₀, hR₀, K0 * (2 * KA * C₁ + C₁ ^ 2), by positivity, fun R hR N θ r_star hθ hrm n m ↦ ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR_pos : 0 < R := by linarith
  by_cases hnm : n = m
  · subst hnm; simp only [scatteringMatrix_diag, Matrix.smul_apply, phaseScatteringMatrix_diag,
      smul_zero, sub_zero, norm_zero]; positivity
  · rw [scatteringMatrix_of_ne _ hnm, Matrix.smul_apply, phaseScatteringMatrix_of_ne _ _ _ hnm,
      smul_eq_mul, scatteringParameterBorn_def]
    let A : ℂ := ((-1 + I) * Complex.exp (-I * (k_b : ℂ) * (R : ℂ))) /
      (4 * Complex.sqrt ((k_b : ℂ) * (Real.pi : ℂ) * (R : ℂ)))
    let p : Fin N → ℂ := fun i ↦ Complex.exp (I * (k_b : ℂ) * (inner ℝ (θ i) r_star : ℂ))
    have hp : ∀ i, ‖p i‖ = 1 := fun i ↦ norm_cexp_I_mul_ofReal_mul k_b (inner ℝ (θ i) r_star)
    have hA_norm : ‖A‖ = KA * R ^ (-(1 / 2 : ℝ)) := norm_asympAmp hk hR_pos
    let u : Fin N → ℂ := fun i ↦ incidentGreen (k_b : ℂ) (R • θ i) r_star
    let e : Fin N → ℂ := fun i ↦ u i - A * p i
    have he : ∀ i, ‖e i‖ ≤ C₁ * R ^ (-(3 / 2 : ℝ)) := fun i ↦ by
      have hasymp : incidentGreenAsymp (k_b : ℂ) (R • θ i) r_star = A * p i := by
        rw [incidentGreenAsymp_def, norm_smul, Real.norm_of_nonneg hR_pos.le, hθ i, mul_one,
          antennaDirection_smul_unitDir hR_pos (θ i) (hθ i)]
      simpa [e, u, hasymp] using hbd R hR (θ i) r_star (hθ i) hrm
    have hexp : Complex.exp (I * (k_b : ℂ) * (inner ℝ (θ n + θ m) r_star : ℂ)) = p m * p n := by
      simp only [p, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    have hid_sub :
        (I * (α : ℂ) ^ 2 * (k_b : ℂ) ^ 2 * (Real.pi : ℂ) / (4 * (ω : ℂ) * (μ_b : ℂ))) *
            anomalyContrast ω ε_b σ_b ε_star σ_star * u m * u n -
          ((α : ℂ) ^ 2 * (k_b : ℂ) * Complex.exp (-2 * I * (k_b : ℂ) * (R : ℂ)) /
            (32 * (R : ℂ) * (ω : ℂ) * (μ_b : ℂ))) *
            anomalyContrast ω ε_b σ_b ε_star σ_star *
            Complex.exp (I * (k_b : ℂ) * (inner ℝ (θ n + θ m) r_star : ℂ)) =
          ((I * (α : ℂ) ^ 2 * (k_b : ℂ) ^ 2 * (Real.pi : ℂ) / (4 * (ω : ℂ) * (μ_b : ℂ))) *
            anomalyContrast ω ε_b σ_b ε_star σ_star) *
            (A * p m * e n + e m * (A * p n) + e m * e n) := by
      have hu_eq : ∀ i, u i = A * p i + e i := fun i ↦ by simp [e]
      rw [hexp, ← scatteringParameterBorn_asymp_coeff hk hR_pos hω hμ α, hu_eq m, hu_eq n]; ring
    rw [hid_sub, norm_mul]
    change K0 * ‖A * p m * e n + e m * (A * p n) + e m * e n‖ ≤
      K0 * (2 * KA * C₁ + C₁ ^ 2) * R ^ (-2 : ℝ)
    have hr21 : R ^ (-(1 / 2 : ℝ)) * R ^ (-(3 / 2 : ℝ)) = R ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hr3 : R ^ (-(3 / 2 : ℝ)) * R ^ (-(3 / 2 : ℝ)) ≤ R ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hR_pos]; exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have ht1 : ‖A * p m * e n‖ ≤ KA * C₁ * R ^ (-2 : ℝ) := by
      rw [norm_mul, norm_mul, hp m, mul_one, hA_norm, ← hr21]
      exact (mul_le_mul_of_nonneg_left (he n) (by positivity)).trans_eq (by ring)
    have ht2 : ‖e m * (A * p n)‖ ≤ KA * C₁ * R ^ (-2 : ℝ) := by
      rw [norm_mul, norm_mul, hp n, mul_one, hA_norm, ← hr21]
      exact (mul_le_mul_of_nonneg_right (he m) (by positivity)).trans_eq (by ring)
    have ht3 : ‖e m * e n‖ ≤ C₁ ^ 2 * R ^ (-2 : ℝ) := by
      rw [norm_mul]
      calc ‖e m‖ * ‖e n‖
          ≤ (C₁ * R ^ (-(3 / 2 : ℝ))) * (C₁ * R ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul (he m) (he n) (norm_nonneg _) (by positivity)
        _ = C₁ ^ 2 * (R ^ (-(3 / 2 : ℝ)) * R ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ C₁ ^ 2 * R ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hr3 (sq_nonneg C₁)
    have hsum : ‖A * p m * e n + e m * (A * p n) + e m * e n‖ ≤
        (2 * KA * C₁ + C₁ ^ 2) * R ^ (-2 : ℝ) := by
      have htri : ‖A * p m * e n + e m * (A * p n) + e m * e n‖ ≤
          ‖A * p m * e n‖ + ‖e m * (A * p n)‖ + ‖e m * e n‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
    exact (mul_le_mul_of_nonneg_left hsum hK0).trans_eq (by ring)

/-! ### Gram factorization and exact rank-1 SVD eigenstructure -/

private lemma signalPhase_mul_star {N : ℕ} (k_b : ℝ) (θ : Fin N → PlaneVec) (r_star : PlaneVec)
    (i : Fin N) :
    signalPhaseVector (k_b : ℂ) θ r_star i * star (signalPhaseVector (k_b : ℂ) θ r_star i) = 1 := by
  have h1 : ‖signalPhaseVector (k_b : ℂ) θ r_star i‖ = 1 := by
    rw [signalPhaseVector_apply]; exact norm_cexp_I_mul_ofReal_mul k_b _
  rw [Complex.star_def, Complex.mul_conj', h1]; norm_num

private lemma phaseScatteringMatrix_eq_mul {N : ℕ} (k_b : ℂ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) {i j : Fin N} (hij : i ≠ j) :
    phaseScatteringMatrix k_b θ r_star i j =
      signalPhaseVector k_b θ r_star i * signalPhaseVector k_b θ r_star j := by
  rw [phaseScatteringMatrix_of_ne _ _ _ hij, signalPhaseVector_apply, signalPhaseVector_apply,
    ← Complex.exp_add, inner_add_left]
  congr 1; push_cast; ring

/-- Exact rank-1 perturbation formula for `M M*` (`MUSIC.tex:292-304`):
`M * Mᴴ = I + (N - 2) v vᴴ`. -/
theorem phaseScatteringMatrix_mul_conjTranspose {N : ℕ} (k_b : ℝ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let v := signalPhaseVector (k_b : ℂ) θ r_star
    M * Mᴴ = (1 : Matrix (Fin N) (Fin N) ℂ) +
      ((N : ℂ) - 2) • Matrix.vecMulVec v.ofLp (star v.ofLp) := by
  intro M v
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  have hterm : ∀ m : Fin N,
      M i m * star (M j m) = if m ∈ ({i, j} : Finset (Fin N)) then 0 else v i * star (v j) := by
    intro m
    by_cases hmi : m = i
    · subst hmi; simp [M]
    · by_cases hmj : m = j
      · subst hmj; simp [M]
      · have hmem : m ∉ ({i, j} : Finset (Fin N)) := by simp [hmi, hmj]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
        change phaseScatteringMatrix (k_b : ℂ) θ r_star i m *
            star (phaseScatteringMatrix (k_b : ℂ) θ r_star j m) = _
        rw [phaseScatteringMatrix_eq_mul _ _ _ (Ne.symm hmi),
          phaseScatteringMatrix_eq_mul _ _ _ (Ne.symm hmj), star_mul]
        calc (v i * v m) * (star (v m) * star (v j))
            = (v i * star (v j)) * (v m * star (v m)) := by ring
          _ = v i * star (v j) := by rw [signalPhase_mul_star k_b θ r_star m, mul_one]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sdiff_eq_filter]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  by_cases hij : i = j
  · subst hij
    have hcard : ({i, i} : Finset (Fin N)).card = 1 := by simp
    have h1N : 1 ≤ N := Fin.pos i
    rw [hcard, Nat.cast_sub h1N, signalPhase_mul_star]; simp; ring
  · have hcard : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair hij
    have h2N : 2 ≤ N := by
      rw [← Fintype.card_fin N, ← Finset.card_univ, ← hcard]
      exact Finset.card_le_card (Finset.subset_univ _)
    rw [hcard, Nat.cast_sub h2N]; simp [hij]

private lemma applyMatrix_one_add_vecMulVec {N : ℕ} (hN : 1 ≤ N) (c : ℂ)
    (v w : EuclideanSpace ℂ (Fin N)) :
    let u := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • v
    applyMatrix ((1 : Matrix (Fin N) (Fin N) ℂ) + c • Matrix.vecMulVec v.ofLp (star v.ofLp)) w =
      w + ((N : ℂ) * c) • ((inner ℂ u w) • u) := by
  intro u
  ext i
  rw [applyMatrix_apply]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have h1 : (∑ m : Fin N, ((if i = m then (1 : ℂ) else 0) + c * (v i * star (v m))) * w m) =
      w i + c * v i * ∑ m : Fin N, star (v m) * w m := by
    rw [Finset.sum_congr rfl (fun m _ ↦ add_mul _ _ _), Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : inner ℂ u w = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ * ∑ m : Fin N, star (v m) * w m := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [u, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply]
    rw [star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
  rw [h1, hinner]
  simp only [u, PiLp.smul_apply, smul_eq_mul]
  calc w i + c * v i * ∑ m : Fin N, star (v m) * w m
      = w i + ((N : ℂ) * c) * ((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ))⁻¹ *
          v i * ∑ m : Fin N, star (v m) * w m := by rw [hsq]; field_simp [hN0]
    _ = w i + (N : ℂ) * c * (((Real.sqrt (N : ℝ) : ℂ))⁻¹ * (∑ m : Fin N, star (v m) * w m) *
          (((Real.sqrt (N : ℝ) : ℂ))⁻¹ * v i)) := by rw [mul_inv]; ring

/-- Operator action of `M M*` in terms of the unit signal vector `u₁ = N^{-1/2} v`. -/
theorem applyMatrix_phaseGram {N : ℕ} (hN : 1 ≤ N) (k_b : ℝ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) (w : EuclideanSpace ℂ (Fin N)) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    applyMatrix (M * Mᴴ) w = w + ((N : ℂ) * ((N : ℂ) - 2)) • ((inner ℂ u₁ w) • u₁) := by
  intro M _
  rw [show M * Mᴴ = (1 : Matrix (Fin N) (Fin N) ℂ) +
      ((N : ℂ) - 2) • Matrix.vecMulVec (signalPhaseVector (k_b : ℂ) θ r_star).ofLp
        (star (signalPhaseVector (k_b : ℂ) θ r_star).ofLp) from
    phaseScatteringMatrix_mul_conjTranspose k_b θ r_star]
  exact applyMatrix_one_add_vecMulVec hN ((N : ℂ) - 2) (signalPhaseVector (k_b : ℂ) θ r_star) w

/-- Action of `M` on `star v` (`M *ᵥ conj v = (N - 1) v`). -/
theorem phaseScatteringMatrix_mulVec_conj_signal {N : ℕ} (k_b : ℝ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let v := signalPhaseVector (k_b : ℂ) θ r_star
    M *ᵥ star v.ofLp = ((N : ℂ) - 1) • v.ofLp := by
  intro M v
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have h1N : 1 ≤ N := Fin.pos i
  calc ∑ m : Fin N, M i m * star (v m)
      = ∑ m ∈ Finset.univ.erase i, M i m * star (v m) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [M]
    _ = ∑ _m ∈ Finset.univ.erase i, v i := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hne : i ≠ m := (Finset.mem_erase.mp hm).1.symm
          change phaseScatteringMatrix (k_b : ℂ) θ r_star i m * star (v m) = v i
          rw [phaseScatteringMatrix_eq_mul _ _ _ hne, mul_assoc,
            signalPhase_mul_star k_b θ r_star m, mul_one]
    _ = ((N : ℂ) - 1) * v i := by simp [Finset.card_erase_of_mem, Nat.cast_sub h1N]

/-- `u₁ = N^{-1/2} v` is an eigenvector of `M M*` with eigenvalue `(N - 1)^2`. -/
theorem applyMatrix_phaseGram_signal {N : ℕ} (hN : 1 ≤ N) (k_b : ℝ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    applyMatrix (M * Mᴴ) u₁ = (((N : ℂ) - 1) ^ 2) • u₁ := by
  intro M u₁
  rw [applyMatrix_phaseGram hN]
  have hu : inner ℂ u₁ u₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unitPhaseVector hN]; norm_num
  rw [hu, one_smul]
  calc u₁ + ((N : ℂ) * ((N : ℂ) - 2)) • u₁
      = (1 : ℂ) • u₁ + ((N : ℂ) * ((N : ℂ) - 2)) • u₁ := by rw [one_smul]
    _ = (((N : ℂ) - 1) ^ 2) • u₁ := by rw [← add_smul]; congr 1; ring

/-- Vectors orthogonal to `u₁` are fixed by `M M*`. -/
theorem applyMatrix_phaseGram_orthogonal {N : ℕ} (hN : 1 ≤ N) (k_b : ℝ) (θ : Fin N → PlaneVec)
    (r_star : PlaneVec) {w : EuclideanSpace ℂ (Fin N)}
    (hw : inner ℂ (((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
        signalPhaseVector (k_b : ℂ) θ r_star) w = 0) :
    applyMatrix (phaseScatteringMatrix (k_b : ℂ) θ r_star *
        (phaseScatteringMatrix (k_b : ℂ) θ r_star)ᴴ) w = w := by
  rw [applyMatrix_phaseGram hN, hw, zero_smul, smul_zero, add_zero]

/-- Proportionality between `gramNoiseOperator M` and `svdNoiseProjector u₁`
(`(N^2 - 2N) / (N - 1)^2 • (I - u₁ u₁*)`). -/
theorem gramNoiseOperator_phaseScatteringMatrix_eq {N : ℕ} (hN : 2 ≤ N) (k_b : ℝ)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) (w : EuclideanSpace ℂ (Fin N)) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    gramNoiseOperator M w =
      ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) •
        svdNoiseProjector u₁ w := by
  intro M u₁
  have hN1 : ((N : ℂ) - 1) ≠ 0 := by
    intro h0; have : (N : ℝ) = 1 := by exact_mod_cast sub_eq_zero.mp h0
    linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hc1 : (1 : ℂ) - (((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) =
      ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hN1]; ring
  have hc2 : (((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) * ((N : ℂ) * ((N : ℂ) - 2)) =
      ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hN1]
  rw [gramNoiseOperator_def, applyMatrix_phaseGram (by omega : 1 ≤ N), svdNoiseProjector_def,
    smul_add, smul_sub]
  have h1 : (((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • ((N : ℂ) * ((N : ℂ) - 2)) • (inner ℂ u₁ w • u₁) =
      ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) • (inner ℂ u₁ w • u₁) := by
    rw [smul_smul, hc2]
  rw [h1]
  calc w - ((((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • w +
        ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) • (inner ℂ u₁ w • u₁))
      = (1 : ℂ) • w - (((N - 1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • w -
          ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) • (inner ℂ u₁ w • u₁) := by
            rw [one_smul, sub_add_eq_sub_sub]
    _ = ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) • w -
          ((((N : ℝ) ^ 2 - 2 * (N : ℝ)) / ((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) • (inner ℂ u₁ w • u₁) := by
            rw [← sub_smul, hc1]

private lemma toEuclideanLin_eq_applyMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : M.toEuclideanLin w = applyMatrix M w := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, applyMatrix_def]

private lemma conjTranspose_mul_phaseScatteringMatrix_apply {N : ℕ} (hN : 1 ≤ N) (k_b : ℝ)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) (w : EuclideanSpace ℂ (Fin N)) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let w₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
      WithLp.toLp 2 (star (signalPhaseVector (k_b : ℂ) θ r_star).ofLp)
    (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) w =
      w + ((N : ℂ) * ((N : ℂ) - 2)) • ((inner ℂ w₁ w) • w₁) := by
  intro M _
  rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul,
    ← Matrix.toEuclideanLin, toEuclideanLin_eq_applyMatrix]
  have hsym : ∀ a b, M a b = M b a := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rfl
    · simp [M, hab, Ne.symm hab, add_comm]
  have hMM := phaseScatteringMatrix_mul_conjTranspose k_b θ r_star
  dsimp only at hMM
  have hkey : Mᴴ * M = (1 : Matrix (Fin N) (Fin N) ℂ) +
      ((N : ℂ) - 2) • Matrix.vecMulVec
        (WithLp.toLp 2 (star (signalPhaseVector (k_b : ℂ) θ r_star).ofLp)).ofLp
        (star (WithLp.toLp 2 (star (signalPhaseVector (k_b : ℂ) θ r_star).ofLp)).ofLp) := by
    ext i j
    have hent : (Mᴴ * M) i j = star ((M * Mᴴ) i j) := by
      simp [Matrix.mul_apply, hsym, mul_comm]
    rw [hent, hMM]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, star_add, star_mul', star_star]
    have hN2 : star ((N : ℂ) - 2) = (N : ℂ) - 2 := by simp
    rw [hN2]; split_ifs <;> simp
  rw [hkey]; exact applyMatrix_one_add_vecMulVec hN ((N : ℂ) - 2) _ w

private lemma sq_singularValues_phaseScatteringMatrix {N : ℕ} (hN : 3 ≤ N) (k_b : ℝ)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) (k : Fin N) :
    (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin.singularValues k ^ 2 =
      if k.1 = 0 then ((N : ℝ) - 1) ^ 2 else 1 := by
  let A := (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin
  let w₁ : EuclideanSpace ℂ (Fin N) := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ •
    WithLp.toLp 2 (star (signalPhaseVector (k_b : ℂ) θ r_star).ofLp)
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (star (signalPhaseVector (k_b : ℂ) θ r_star).ofLp)‖ ^ 2 = N := by
      rw [EuclideanSpace.norm_sq_eq]; simp [norm_cexp_I_mul_ofReal_mul]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_sq (norm_nonneg _), hsq]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))).ne'
  let i₀ : Fin N := ⟨0, by omega⟩
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card (Fin N) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℂ (({i₀} : Set (Fin N)).domRestrict fun _ ↦ w₁) := by
    refine orthonormal_iff_ite.mpr fun a b ↦ ?_
    have ha : a = ⟨i₀, Set.mem_singleton i₀⟩ := Subtype.ext a.2
    have hb : b = ⟨i₀, Set.mem_singleton i₀⟩ := Subtype.ext b.2
    subst ha hb; simp [inner_self_eq_norm_sq_to_K, hw₁_norm]
  obtain ⟨e, he0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hei₀ : e i₀ = w₁ := he0 i₀ (Set.mem_singleton i₀)
  let μ : Fin N → ℝ := fun i ↦ if i.1 = 0 then ((N : ℝ) - 1) ^ 2 else 1
  have hμ : Antitone μ := by
    have hμ_ge : 1 ≤ ((N : ℝ) - 1) ^ 2 := by
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [μ, ha, hb, hμ_ge]
    have hab' : (a : ℕ) ≤ (b : ℕ) := hab; omega
  have he : ∀ i : Fin N, (LinearMap.adjoint A ∘ₗ A) (e i) = (μ i : ℂ) • e i := by
    intro i
    rw [conjTranspose_mul_phaseScatteringMatrix_apply (by omega : 1 ≤ N)]
    by_cases hi : i.1 = 0
    · have hii : inner ℂ w₁ w₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw₁_norm]; norm_num
      rw [show i = i₀ from Fin.ext hi, hei₀, hii, one_smul]
      simp only [μ, i₀, ↓reduceIte]
      calc w₁ + ((N : ℂ) * ((N : ℂ) - 2)) • w₁
          = (1 : ℂ) • w₁ + ((N : ℂ) * ((N : ℂ) - 2)) • w₁ := by rw [one_smul]
        _ = ((((N : ℝ) - 1) ^ 2 : ℝ) : ℂ) • w₁ := by rw [← add_smul]; congr 1; push_cast; ring
    · have hii : inner ℂ w₁ (e i) = 0 := by
        rw [← hei₀]; exact e.orthonormal.2 (Ne.symm (fun h ↦ hi (congrArg Fin.val h)))
      change e i + ((N : ℂ) * ((N : ℂ) - 2)) • (inner ℂ w₁ (e i) • w₁) = (μ i : ℂ) • e i
      rw [hii, zero_smul, smul_zero, add_zero]; simp [μ, hi]
  exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis A e hμ he k

/-- Largest singular value `σ₀` of `phaseScatteringMatrix` equals `N - 1` for `3 ≤ N`. -/
theorem singularValues_phaseScatteringMatrix_zero {N : ℕ} (hN : 3 ≤ N) (k_b : ℝ)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin.singularValues 0 = (N : ℝ) - 1 := by
  have hsq := sq_singularValues_phaseScatteringMatrix hN k_b θ r_star ⟨0, by omega⟩
  simp only [↓reduceIte] at hsq
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hnn := (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin.singularValues_nonneg 0
  exact (sq_eq_sq₀ hnn hN1).mp hsq

/-- Remaining `N - 1` singular values `σ_k` (`1 ≤ k < N`) of `phaseScatteringMatrix` equal `1`. -/
theorem singularValues_phaseScatteringMatrix_of_pos {N : ℕ} (hN : 3 ≤ N) (k_b : ℝ)
    (θ : Fin N → PlaneVec) (r_star : PlaneVec) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin.singularValues k = 1 := by
  have hsq := sq_singularValues_phaseScatteringMatrix hN k_b θ r_star ⟨k, hkN⟩
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte] at hsq
  have hnn := (phaseScatteringMatrix (k_b : ℂ) θ r_star).toEuclideanLin.singularValues_nonneg k
  exact (sq_eq_sq₀ hnn zero_le_one).mp (by simpa using hsq)

/-- First left singular vector of `phaseScatteringMatrix` is a unit complex scalar multiple of
`u₁ = N^{-1/2} v`. -/
theorem exists_leftSingularVector_phaseScatteringMatrix_zero {N : ℕ} (hN : 3 ≤ N)
    (k_b : ℝ) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    ∃ c : ℂ, ‖c‖ = 1 ∧
      M.toEuclideanLin.leftSingularVector
        ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩ = c • u₁ := by
  intro M u₁
  let A := M.toEuclideanLin
  have hdim : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) := ⟨0, hdim⟩
  let u₀ : EuclideanSpace ℂ (Fin N) := A.leftSingularVector i₀
  have hσ0 : A.singularValues 0 = (N : ℝ) - 1 :=
    singularValues_phaseScatteringMatrix_zero hN k_b θ r_star
  have heig : (A ∘ₗ LinearMap.adjoint A) u₀ = (((N : ℂ) - 1) ^ 2) • u₀ := by
    have h := A.self_comp_adjoint_leftSingularVector i₀
    change (A ∘ₗ LinearMap.adjoint A) u₀ = ((A.singularValues 0 ^ 2 : ℝ) : ℂ) • u₀ at h
    rw [hσ0] at h; push_cast at h; exact h
  have hgram : (A ∘ₗ LinearMap.adjoint A) u₀ = applyMatrix (M * Mᴴ) u₀ := by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul,
      ← Matrix.toEuclideanLin, toEuclideanLin_eq_applyMatrix]
  rw [hgram, applyMatrix_phaseGram (by omega : 1 ≤ N)] at heig
  change u₀ + ((N : ℂ) * ((N : ℂ) - 2)) • ((inner ℂ u₁ u₀) • u₁) =
    (((N : ℂ) - 1) ^ 2) • u₀ at heig
  have hsc : ((N : ℂ) * ((N : ℂ) - 2)) • ((inner ℂ u₁ u₀) • u₁) =
      ((N : ℂ) * ((N : ℂ) - 2)) • u₀ := by
    have h := eq_sub_of_add_eq' heig
    rwa [show ((N : ℂ) - 1) ^ 2 • u₀ - u₀ = ((N : ℂ) * ((N : ℂ) - 2)) • u₀ by
      rw [show ((N : ℂ) * ((N : ℂ) - 2)) = ((N : ℂ) - 1) ^ 2 - 1 by ring, sub_smul, one_smul]] at h
  have hne : (N : ℂ) * ((N : ℂ) - 2) ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN2 : (N : ℂ) - 2 ≠ 0 := by
      intro h0; have : (N : ℝ) = 2 := by exact_mod_cast sub_eq_zero.mp h0
      linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN]
    exact mul_ne_zero hN0 hN2
  have hu₀_eq : u₀ = (inner ℂ u₁ u₀) • u₁ := (smul_right_inj hne).mp hsc.symm
  have hσ_ne : A.singularValues i₀ ≠ 0 := by
    change A.singularValues 0 ≠ 0; rw [hσ0]
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [u₀] using (A.orthonormal_leftSingularVector.1 ⟨i₀, hσ_ne⟩)
  refine ⟨inner ℂ u₁ u₀, ?_, hu₀_eq⟩
  have h1 := hu₀_norm
  rwa [hu₀_eq, norm_smul, norm_unitPhaseVector (by omega : 1 ≤ N), mul_one] at h1

/-- The exact rank-1 SVD noise projector associated with `phaseScatteringMatrix` equals
`svdNoiseProjector u₁`. -/
theorem svdNoiseProjector_leftSingularVector_phaseScatteringMatrix {N : ℕ} (hN : 3 ≤ N)
    (k_b : ℝ) (θ : Fin N → PlaneVec) (r_star : PlaneVec) :
    let M := phaseScatteringMatrix (k_b : ℂ) θ r_star
    let u₁ := ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • signalPhaseVector (k_b : ℂ) θ r_star
    svdNoiseProjector (M.toEuclideanLin.leftSingularVector
      ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩) = svdNoiseProjector u₁ := by
  intro M u₁
  obtain ⟨c, hc, hu⟩ := exists_leftSingularVector_phaseScatteringMatrix_zero hN k_b θ r_star
  ext w i
  dsimp only [u₁] at hu ⊢
  rw [hu, svdNoiseProjector_def, svdNoiseProjector_def, inner_smul_left, smul_smul]
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj', hc]; norm_num
  rw [mul_right_comm, hcc, one_mul]

end Papers.arxiv_2307_05331
