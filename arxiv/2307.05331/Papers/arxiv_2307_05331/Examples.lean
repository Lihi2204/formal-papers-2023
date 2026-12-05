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

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2307_05331.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Sqrt

/-!
# Section 4 Simulation Setup and Background-Parameter Examples

Formalizes the synthetic microwave simulation setup and analytical sensitivity results from
Section 4 (, lines 377–514) of Won-Kwang Park, *Application of MUSIC-type imaging
for anomaly detection without background information* (`arXiv:2307.05331v1`), under standard
Lean axioms.

## Main declarations

- Simulation configuration: `simAntennaCount`, `simRadius`,
  `simROIRadius`, `simFreq`, `simOmega`, `simEps0`, `simMuB`, `simEpsB`, `simSigmaB`,
  `simPos1`, `simAlpha1`, `simEps1`, `simSigma1`, `simPos2`, `simAlpha2`, `simEps2`, `simSigma2`,
  `simROI`, `simAnomaly1`, `simAnomaly2`, `circularAntennaPos_notMem_simROI`,
  `simAnomaly1_subset_simROI`, `simAnomaly2_subset_simROI`, `disjoint_simAnomaly1_simAnomaly2`,
  `sim_lowLoss_strong`, `sim_lowLoss_condition`, `sim_wavelength_condition`,
  `sim_wavelength_condition_anomaly2`.
- General `principalWavenumber` algebra: `sq_principalWavenumber`, `wavenumberSq_eq`,
  `wavenumberSq_mem_slitPlane`, `principalWavenumber_re_pos`, `principalWavenumber_im_nonneg`,
  `principalWavenumber_ne_zero`, `principalWavenumber_div_eq_sqrt_div`.
- Example  (Figures , ):
  `principalWavenumber_div_mu`, `shiftedPeakLocation_zero`, `norm_shiftedPeak_mu_lt`,
  `norm_shiftedPeak_mu_gt`, `shiftedPeak_mu_eq`, `sim_example_mu_witnesses`.
- Example  (Figures , ):
  `principalWavenumber_div_eps`, `norm_principalWavenumber_div_eps_lt_one_iff`,
  `one_lt_norm_principalWavenumber_div_eps_iff`, `principalWavenumber_div_eps_zero`,
  `norm_shiftedPeak_eps_lt`, `norm_shiftedPeak_eps_gt`,
  `norm_principalWavenumber_div_eps_sub_sqrt_le`, `tendsto_principalWavenumber_div_eps`,
  `sim_example_eps_witnesses`.
- Example  (Figures , ):
  `toComplexPlane`, `principalWavenumber_div_sigma`,
  `norm_principalWavenumber_div_sigma_sub_one_le`, `tendsto_principalWavenumber_div_sigma`,
  `tendsto_smul_toComplexPlane_sigma`, `tendsto_shiftedPeak_re_sigma`,
  `principalWavenumber_div_sigma_im_ne_zero`, `no_real_multiple_principalWavenumber_sigma`,
  `norm_wavenumber_smul_sub_ge`, `exists_pos_norm_wavenumber_smul_sub_ge`,
  `tendsto_norm_principalWavenumber_div_sigma_atTop`, `sim_example_sigma_witnesses`.

## Source correspondence

- `MUSIC.tex`: Section 4 (, Figure
  , Examples , , ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05331

open Complex Real Filter
open scoped Topology

/-! ### Simulation configuration parameters and geometric properties -/

/-- Number of dipole antennas `N = 16` in the simulation circular array. -/
def simAntennaCount : ℕ := 16
/-- Unfolding formula for `simAntennaCount`. -/
theorem simAntennaCount_def : simAntennaCount = 16 := by rfl
/-- Radius `0.09` meters of the circular dipole antenna array. -/
noncomputable def simRadius : ℝ := 0.09
/-- Unfolding formula for `simRadius`. -/
theorem simRadius_def : simRadius = 0.09 := by rfl
/-- Radius `0.085` meters of the circular region of interest. -/
noncomputable def simROIRadius : ℝ := 0.085
/-- Unfolding formula for `simROIRadius`. -/
theorem simROIRadius_def : simROIRadius = 0.085 := by rfl
/-- Ordinary operating frequency `f = 10^9` hertz. -/
noncomputable def simFreq : ℝ := 1e9
/-- Unfolding formula for `simFreq`. -/
theorem simFreq_def : simFreq = 1e9 := by rfl
/-- Angular frequency `ω = 2 π f` in the simulation setup. -/
noncomputable def simOmega : ℝ := 2 * Real.pi * simFreq
/-- Unfolding formula for `simOmega`. -/
theorem simOmega_def : simOmega = 2 * Real.pi * simFreq := by rfl
/-- Vacuum permittivity `ε_0 = 8.854e-12` farads per meter. -/
noncomputable def simEps0 : ℝ := 8.854e-12
/-- Unfolding formula for `simEps0`. -/
theorem simEps0_def : simEps0 = 8.854e-12 := by rfl
/-- Constant background magnetic permeability `μ_b = 1.257e-6` henries per meter. -/
noncomputable def simMuB : ℝ := 1.257e-6
/-- Unfolding formula for `simMuB`. -/
theorem simMuB_def : simMuB = 1.257e-6 := by rfl
/-- Background dielectric permittivity `ε_b = 20 ε_0`. -/
noncomputable def simEpsB : ℝ := 20 * simEps0
/-- Unfolding formula for `simEpsB`. -/
theorem simEpsB_def : simEpsB = 20 * simEps0 := by rfl
/-- Background electric conductivity `σ_b = 0.2` siemens per meter. -/
noncomputable def simSigmaB : ℝ := 0.2
/-- Unfolding formula for `simSigmaB`. -/
theorem simSigmaB_def : simSigmaB = 0.2 := by rfl
/-- Center `(0.01, 0.03)` in meters of the first anomaly ball. -/
noncomputable def simPos1 : PlaneVec := WithLp.toLp 2 ![0.01, 0.03]
/-- Unfolding formula for `simPos1`. -/
theorem simPos1_def : simPos1 = WithLp.toLp 2 ![0.01, 0.03] := by rfl
/-- First coordinate of `simPos1`. -/
@[simp] theorem simPos1_zero : simPos1 0 = 0.01 := by rfl
/-- Second coordinate of `simPos1`. -/
@[simp] theorem simPos1_one : simPos1 1 = 0.03 := by rfl
/-- Radius `0.01` meters of the first anomaly ball. -/
noncomputable def simAlpha1 : ℝ := 0.01
/-- Unfolding formula for `simAlpha1`. -/
theorem simAlpha1_def : simAlpha1 = 0.01 := by rfl
/-- Permittivity `ε_1 = 55 ε_0` of the first anomaly. -/
noncomputable def simEps1 : ℝ := 55 * simEps0
/-- Unfolding formula for `simEps1`. -/
theorem simEps1_def : simEps1 = 55 * simEps0 := by rfl
/-- Conductivity `σ_1 = 1.2` siemens per meter of the first anomaly. -/
noncomputable def simSigma1 : ℝ := 1.2
/-- Unfolding formula for `simSigma1`. -/
theorem simSigma1_def : simSigma1 = 1.2 := by rfl
/-- Center `(-0.04, -0.02)` in meters of the second anomaly ball. -/
noncomputable def simPos2 : PlaneVec := WithLp.toLp 2 ![-0.04, -0.02]
/-- Unfolding formula for `simPos2`. -/
theorem simPos2_def : simPos2 = WithLp.toLp 2 ![-0.04, -0.02] := by rfl
/-- First coordinate of `simPos2`. -/
@[simp] theorem simPos2_zero : simPos2 0 = -0.04 := by rfl
/-- Second coordinate of `simPos2`. -/
@[simp] theorem simPos2_one : simPos2 1 = -0.02 := by rfl
/-- Radius `0.01` meters of the second anomaly ball. -/
noncomputable def simAlpha2 : ℝ := 0.01
/-- Unfolding formula for `simAlpha2`. -/
theorem simAlpha2_def : simAlpha2 = 0.01 := by rfl
/-- Permittivity `ε_2 = 45 ε_0` of the second anomaly. -/
noncomputable def simEps2 : ℝ := 45 * simEps0
/-- Unfolding formula for `simEps2`. -/
theorem simEps2_def : simEps2 = 45 * simEps0 := by rfl
/-- Conductivity `σ_2 = 1.0` siemens per meter of the second anomaly. -/
noncomputable def simSigma2 : ℝ := 1.0
/-- Unfolding formula for `simSigma2`. -/
theorem simSigma2_def : simSigma2 = 1.0 := by rfl
/-- Open circular region of interest centered at the origin with radius `simROIRadius`. -/
noncomputable def simROI : Set PlaneVec := Metric.ball 0 simROIRadius
/-- Unfolding formula for `simROI`. -/
theorem simROI_def : simROI = Metric.ball 0 simROIRadius := by rfl
/-- First small circular anomaly ball centered at `simPos1` with radius `simAlpha1`. -/
noncomputable def simAnomaly1 : Set PlaneVec := Metric.ball simPos1 simAlpha1
/-- Unfolding formula for `simAnomaly1`. -/
theorem simAnomaly1_def : simAnomaly1 = Metric.ball simPos1 simAlpha1 := by rfl
/-- Second small circular anomaly ball centered at `simPos2` with radius `simAlpha2`. -/
noncomputable def simAnomaly2 : Set PlaneVec := Metric.ball simPos2 simAlpha2
/-- Unfolding formula for `simAnomaly2`. -/
theorem simAnomaly2_def : simAnomaly2 = Metric.ball simPos2 simAlpha2 := by rfl

private theorem simFreq_pos : 0 < simFreq := by rw [simFreq_def]; norm_num
private theorem simOmega_pos : 0 < simOmega := by
  rw [simOmega_def]; positivity [Real.pi_pos, simFreq_pos]
private theorem simMuB_pos : 0 < simMuB := by rw [simMuB_def]; norm_num
private theorem simEpsB_pos : 0 < simEpsB := by rw [simEpsB_def, simEps0_def]; positivity
private theorem simSigmaB_nonneg : 0 ≤ simSigmaB := by rw [simSigmaB_def]; norm_num

private theorem norm_unitDir_sim (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

private theorem norm_circularAntennaPos_sim {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (n : Fin N) :
    ‖circularAntennaPos R N n‖ = R := by
  rw [circularAntennaPos_def, norm_smul, Real.norm_of_nonneg hR, norm_unitDir_sim, mul_one]

/-- Every simulation antenna lies strictly outside the region of interest `simROI`. -/
theorem circularAntennaPos_notMem_simROI (n : Fin simAntennaCount) :
    circularAntennaPos simRadius simAntennaCount n ∉ simROI := by
  rw [simROI_def, Metric.mem_ball, dist_zero_right,
    norm_circularAntennaPos_sim (by rw [simRadius_def]; norm_num), simRadius_def, simROIRadius_def]
  norm_num

/-- Nonvanishing of the center `simPos1`. -/
theorem simPos1_ne_zero : simPos1 ≠ 0 := fun h ↦ by
  have h0 : simPos1 0 = (0 : PlaneVec) 0 := congrArg (fun x : PlaneVec ↦ x 0) h; norm_num at h0

/-- Nonvanishing of the center `simPos2`. -/
theorem simPos2_ne_zero : simPos2 ≠ 0 := fun h ↦ by
  have h0 : simPos2 0 = (0 : PlaneVec) 0 := congrArg (fun x : PlaneVec ↦ x 0) h; norm_num at h0

private theorem ball_subset_simROI_of_sq {c : PlaneVec} {α : ℝ} (hα : α ≤ 0.01)
    (hsq : c 0 ^ 2 + c 1 ^ 2 ≤ 0.075 ^ 2) : Metric.ball c α ⊆ simROI := fun r hr ↦ by
  rw [Metric.mem_ball] at hr; rw [simROI_def, Metric.mem_ball, simROIRadius_def]
  have hnorm : dist c 0 ≤ 0.075 := by
    rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg c) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact hsq
  linarith [dist_triangle r c 0]

/-- The first anomaly ball `simAnomaly1` is contained in the region of interest `simROI`. -/
theorem simAnomaly1_subset_simROI : simAnomaly1 ⊆ simROI := by
  rw [simAnomaly1_def]; exact ball_subset_simROI_of_sq (by rw [simAlpha1_def]) (by simp; norm_num)

/-- The second anomaly ball `simAnomaly2` is contained in the region of interest `simROI`. -/
theorem simAnomaly2_subset_simROI : simAnomaly2 ⊆ simROI := by
  rw [simAnomaly2_def]; exact ball_subset_simROI_of_sq (by rw [simAlpha2_def]) (by simp; norm_num)

/-- The two simulation anomaly balls `simAnomaly1` and `simAnomaly2` are disjoint. -/
theorem disjoint_simAnomaly1_simAnomaly2 : Disjoint simAnomaly1 simAnomaly2 := by
  rw [simAnomaly1_def, simAnomaly2_def]; refine Metric.ball_disjoint_ball ?_
  rw [simAlpha1_def, simAlpha2_def, dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, simPos1_zero, simPos1_one, simPos2_zero, simPos2_one]; norm_num

/-- Strong low-loss verification `σ_b < 0.2 (ω ε_b)` for the simulation parameters. -/
theorem sim_lowLoss_strong : simSigmaB < 0.2 * (simOmega * simEpsB) := by
  rw [simSigmaB_def, simOmega_def, simFreq_def, simEpsB_def, simEps0_def]
  nlinarith [Real.pi_gt_three]

/-- Low-loss condition `σ_b < ω ε_b` for the simulation background medium. -/
theorem sim_lowLoss_condition : simSigmaB < simOmega * simEpsB := by
  linarith [sim_lowLoss_strong, mul_pos simOmega_pos simEpsB_pos]

private theorem sim_wavelength_condition_aux {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hbound : 4 * α ^ 2 * (ε / simEpsB) * (simFreq ^ 2 * (simMuB * simEpsB)) < 1) :
    2 * α * Real.sqrt (ε / simEpsB) <
      2 * Real.pi / (simOmega * Real.sqrt (simMuB * simEpsB)) := by
  have hden_pos : 0 < simFreq * Real.sqrt (simMuB * simEpsB) :=
    mul_pos simFreq_pos (Real.sqrt_pos.mpr (mul_pos simMuB_pos simEpsB_pos))
  rw [show 2 * Real.pi / (simOmega * Real.sqrt (simMuB * simEpsB)) =
      1 / (simFreq * Real.sqrt (simMuB * simEpsB)) by
    rw [simOmega_def]; field_simp [Real.pi_ne_zero, simFreq_pos.ne',
      (Real.sqrt_pos.mpr (mul_pos simMuB_pos simEpsB_pos)).ne'],
    lt_div_iff₀ hden_pos, ← sq_lt_sq₀ (by positivity) zero_le_one, one_pow]
  simp only [mul_pow, Real.sq_sqrt (div_pos hε simEpsB_pos).le,
    Real.sq_sqrt (mul_pos simMuB_pos simEpsB_pos).le]; linarith

/-- Small-anomaly wavelength bound for the first simulation anomaly. -/
theorem sim_wavelength_condition :
    2 * simAlpha1 * Real.sqrt (simEps1 / simEpsB) <
      2 * Real.pi / (simOmega * Real.sqrt (simMuB * simEpsB)) := by
  refine sim_wavelength_condition_aux (by rw [simAlpha1_def]; norm_num)
    (by rw [simEps1_def, simEps0_def]; positivity) ?_
  rw [simAlpha1_def, simEps1_def, simEpsB_def, simEps0_def, simFreq_def, simMuB_def]; norm_num

/-- Small-anomaly wavelength bound for the second simulation anomaly. -/
theorem sim_wavelength_condition_anomaly2 :
    2 * simAlpha2 * Real.sqrt (simEps2 / simEpsB) <
      2 * Real.pi / (simOmega * Real.sqrt (simMuB * simEpsB)) := by
  refine sim_wavelength_condition_aux (by rw [simAlpha2_def]; norm_num)
    (by rw [simEps2_def, simEps0_def]; positivity) ?_
  rw [simAlpha2_def, simEps2_def, simEpsB_def, simEps0_def, simFreq_def, simMuB_def]; norm_num

/-! ### General `principalWavenumber` algebra -/

/-- Squaring `principalWavenumber` recovers `wavenumberSq`. -/
theorem sq_principalWavenumber (ω μ ε σ : ℝ) :
    principalWavenumber ω μ ε σ ^ 2 = wavenumberSq ω μ ε σ := by
  rw [principalWavenumber_def, Complex.sq_sqrt]

/-- Explicit Cartesian decomposition of `wavenumberSq` for nonzero angular frequency `ω`. -/
theorem wavenumberSq_eq {ω : ℝ} (hω : ω ≠ 0) (μ ε σ : ℝ) :
    wavenumberSq ω μ ε σ = ((ω ^ 2 * μ * ε : ℝ) : ℂ) + ((ω * μ * σ : ℝ) : ℂ) * I := by
  rw [wavenumberSq_def]; push_cast; field_simp [ofReal_ne_zero.mpr hω]

/-- Real part of `wavenumberSq` for `ω ≠ 0`. -/
theorem wavenumberSq_re {ω : ℝ} (hω : ω ≠ 0) (μ ε σ : ℝ) :
    (wavenumberSq ω μ ε σ).re = ω ^ 2 * μ * ε := by
  rw [wavenumberSq_eq hω, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- Imaginary part of `wavenumberSq` for `ω ≠ 0`. -/
theorem wavenumberSq_im {ω : ℝ} (hω : ω ≠ 0) (μ ε σ : ℝ) :
    (wavenumberSq ω μ ε σ).im = ω * μ * σ := by
  rw [wavenumberSq_eq hω, add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- For positive `(ω, μ, ε)`, `wavenumberSq` lies in the complex slit plane. -/
theorem wavenumberSq_mem_slitPlane {ω μ ε : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hε : 0 < ε)
    (σ : ℝ) : wavenumberSq ω μ ε σ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; rw [wavenumberSq_re hω.ne']; positivity

/-- For positive `(ω, μ, ε)`, `principalWavenumber` has strictly positive real part. -/
theorem principalWavenumber_re_pos {ω μ ε : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hε : 0 < ε)
    (σ : ℝ) : 0 < (principalWavenumber ω μ ε σ).re := by
  rw [principalWavenumber_def, Complex.sqrt_re_pos_iff]; exact wavenumberSq_mem_slitPlane hω hμ hε σ

/-- For positive `(ω, μ)` and `0 ≤ σ`, `principalWavenumber` has nonnegative imaginary part. -/
theorem principalWavenumber_im_nonneg {ω μ ε σ : ℝ} (hω : 0 < ω) (hμ : 0 < μ)
    (hσ : 0 ≤ σ) : 0 ≤ (principalWavenumber ω μ ε σ).im := by
  rw [principalWavenumber_def]
  exact Complex.sqrt_im_nonneg (by rw [wavenumberSq_im hω.ne']; positivity)

/-- For positive `(ω, μ, ε)`, `principalWavenumber` is nonzero. -/
theorem principalWavenumber_ne_zero {ω μ ε : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hε : 0 < ε)
    (σ : ℝ) : principalWavenumber ω μ ε σ ≠ 0 := fun h ↦ by
  have hre := principalWavenumber_re_pos hω hμ hε σ; rw [h, zero_re] at hre; exact lt_irrefl 0 hre

private theorem complex_eq_of_sq_eq_of_re_pos {u v : ℂ} (hsq : u ^ 2 = v ^ 2)
    (hu : 0 < u.re) (hv : 0 < v.re) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · linarith [show u.re = -v.re by rw [h, neg_re]]

private theorem complex_div_re_pos {z w : ℂ} (hzre : 0 < z.re) (hzim : 0 ≤ z.im)
    (hwre : 0 < w.re) (hwim : 0 ≤ w.im) : 0 < (z / w).re := by
  rw [Complex.div_re, ← add_div]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hzre hwre) (mul_nonneg hzim hwim))
    (by rw [Complex.normSq_apply]; positivity)

private theorem norm_complex_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (Complex.sqrt z)), ← norm_pow, Complex.sq_sqrt]

private theorem complex_sqrt_ofReal_pos {x : ℝ} (hx : 0 < x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) :=
  complex_eq_of_sq_eq_of_re_pos (by rw [Complex.sq_sqrt, ← ofReal_pow, Real.sq_sqrt hx.le])
    (by rw [Complex.sqrt_re_pos_iff, Complex.ofReal_mem_slitPlane]; exact hx)
    (by rw [ofReal_re]; exact Real.sqrt_pos.mpr hx)

/-- Exact square-root quotient identity for two wavenumbers in the physical quadrant. -/
theorem principalWavenumber_div_eq_sqrt_div {ω μ_b μ_a ε_b ε_a σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hμa : 0 < μ_a) (hεb : 0 < ε_b) (hεa : 0 < ε_a)
    (hσb : 0 ≤ σ_b) (hσa : 0 ≤ σ_a) :
    principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_a ε_a σ_a =
      Complex.sqrt (wavenumberSq ω μ_b ε_b σ_b / wavenumberSq ω μ_a ε_a σ_a) := by
  refine complex_eq_of_sq_eq_of_re_pos
    (by rw [div_pow, sq_principalWavenumber, sq_principalWavenumber, Complex.sq_sqrt])
    (complex_div_re_pos (principalWavenumber_re_pos hω hμb hεb σ_b)
      (principalWavenumber_im_nonneg hω hμb hσb) (principalWavenumber_re_pos hω hμa hεa σ_a)
      (principalWavenumber_im_nonneg hω hμa hσa)) ?_
  rw [Complex.sqrt_re_pos_iff, Complex.mem_slitPlane_iff]
  exact Or.inl <| complex_div_re_pos (by rw [wavenumberSq_re hω.ne']; positivity)
    (by rw [wavenumberSq_im hω.ne']; positivity) (by rw [wavenumberSq_re hω.ne']; positivity)
    (by rw [wavenumberSq_im hω.ne']; positivity)

private theorem wavenumberSq_div_eq {ω : ℝ} (hω : ω ≠ 0) (μ_b μ_a ε_b ε_a σ_b σ_a : ℝ) :
    wavenumberSq ω μ_b ε_b σ_b / wavenumberSq ω μ_a ε_a σ_a = ((μ_b : ℂ) / (μ_a : ℂ)) *
      ((((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) / (((ω * ε_a : ℝ) : ℂ) + I * (σ_a : ℂ))) := by
  rw [wavenumberSq_eq hω, wavenumberSq_eq hω]; push_cast
  have hnum : (ω : ℂ) ^ 2 * (μ_b : ℂ) * (ε_b : ℂ) + (ω : ℂ) * (μ_b : ℂ) * (σ_b : ℂ) * I =
      (ω : ℂ) * ((μ_b : ℂ) * ((ω : ℂ) * (ε_b : ℂ) + I * (σ_b : ℂ))) := by ring
  have hden : (ω : ℂ) ^ 2 * (μ_a : ℂ) * (ε_a : ℂ) + (ω : ℂ) * (μ_a : ℂ) * (σ_a : ℂ) * I =
      (ω : ℂ) * ((μ_a : ℂ) * ((ω : ℂ) * (ε_a : ℂ) + I * (σ_a : ℂ))) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (ofReal_ne_zero.mpr hω), ← div_mul_div_comm]

private theorem linearLoss_ne_zero {ω ε : ℝ} (hω : 0 < ω) (hε : 0 < ε) (σ : ℝ) :
    (((ω * ε : ℝ) : ℂ) + I * (σ : ℂ)) ≠ 0 := fun h ↦ by
  have hre : ((((ω * ε : ℝ) : ℂ) + I * (σ : ℂ))).re = ω * ε := by simp
  rw [h, zero_re] at hre; linarith [mul_pos hω hε]

private theorem norm_sub_le_norm_sq_sub_div {z : ℂ} {s : ℝ}
    (hz : 0 < z.re) (hs : 0 < s) : ‖z - (s : ℂ)‖ ≤ ‖z ^ 2 - (s : ℂ) ^ 2‖ / s := by
  have hsum : s ≤ ‖z + (s : ℂ)‖ :=
    le_trans (by rw [add_re, ofReal_re]; linarith) (Complex.re_le_norm (z + (s : ℂ)))
  rw [le_div_iff₀ hs]
  calc ‖z - (s : ℂ)‖ * s ≤ ‖z - (s : ℂ)‖ * ‖z + (s : ℂ)‖ := by gcongr
    _ = ‖(z - (s : ℂ)) * (z + (s : ℂ))‖ := (Complex.norm_mul _ _).symm
    _ = ‖z ^ 2 - (s : ℂ) ^ 2‖ := by ring_nf

/-! ### Example 4.1: Inaccurate background permeability -/

/-- Exact real wavenumber ratio `k_bw / k_aw = √(μ_b / μ_a)` when only `μ_a` varies. -/
theorem principalWavenumber_div_mu {ω μ_b μ_a ε_b σ_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hμa : 0 < μ_a) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) :
    principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_a ε_b σ_b =
      (Real.sqrt (μ_b / μ_a) : ℂ) := by
  rw [principalWavenumber_div_eq_sqrt_div hω hμb hμa hεb hεb hσb hσb, wavenumberSq_div_eq hω.ne',
    div_self (linearLoss_ne_zero hω hεb σ_b), mul_one, ← ofReal_div]
  exact complex_sqrt_ofReal_pos (div_pos hμb hμa)

/-- An anomaly centered at the origin experiences no shift for any wavenumbers. -/
theorem shiftedPeakLocation_zero (k_b k_a : ℝ) : shiftedPeakLocation k_b k_a 0 = 0 := by
  simp [shiftedPeakLocation_def]

private theorem norm_shiftedPeak_sqrt_ratio_lt {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ‖shiftedPeakLocation (Real.sqrt (a / b)) 1 r_star‖ < ‖r_star‖ := by
  rw [shiftedPeakLocation_def, div_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hr)
    ((Real.sqrt_lt' one_pos).2 (by rw [one_pow, div_lt_one (ha.trans hab)]; exact hab))

private theorem norm_shiftedPeak_sqrt_ratio_gt {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ‖r_star‖ < ‖shiftedPeakLocation (Real.sqrt (a / b)) 1 r_star‖ := by
  rw [shiftedPeakLocation_def, div_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hr)
    ((Real.lt_sqrt zero_le_one).2 (by rw [one_pow, one_lt_div hb]; exact hba))

/-- Overestimating permeability (`μ_a > μ_b`) shifts the peak strictly closer to the origin. -/
theorem norm_shiftedPeak_mu_lt {μ_b μ_a : ℝ} (hμb : 0 < μ_b) (hμ : μ_b < μ_a)
    {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ‖shiftedPeakLocation (Real.sqrt (μ_b / μ_a)) 1 r_star‖ < ‖r_star‖ :=
  norm_shiftedPeak_sqrt_ratio_lt hμb hμ hr

/-- Underestimating permeability (`μ_a < μ_b`) shifts the peak strictly farther from the origin. -/
theorem norm_shiftedPeak_mu_gt {μ_b μ_a : ℝ} (hμa : 0 < μ_a) (hμ : μ_a < μ_b)
    {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ‖r_star‖ < ‖shiftedPeakLocation (Real.sqrt (μ_b / μ_a)) 1 r_star‖ :=
  norm_shiftedPeak_sqrt_ratio_gt hμa hμ hr

/-- Exact permeability (`μ_a = μ_b > 0`) preserves the true anomaly center `r_star`. -/
theorem shiftedPeak_mu_eq {μ_b μ_a : ℝ} (hμb : 0 < μ_b) (hμ : μ_a = μ_b) (r_star : PlaneVec) :
    shiftedPeakLocation (Real.sqrt (μ_b / μ_a)) 1 r_star = r_star := by
  rw [shiftedPeakLocation_def, div_one, hμ, div_self hμb.ne', Real.sqrt_one, one_smul]

/-- Simulation witness checks for inaccurate permeability ratios `{1, 2, 10, 0.5, 0.2, 0.1}`. -/
theorem sim_example_mu_witnesses :
    shiftedPeakLocation (Real.sqrt (simMuB / (1 * simMuB))) 1 simPos1 = simPos1 ∧
    ‖shiftedPeakLocation (Real.sqrt (simMuB / (2 * simMuB))) 1 simPos1‖ < ‖simPos1‖ ∧
    ‖shiftedPeakLocation (Real.sqrt (simMuB / (10 * simMuB))) 1 simPos1‖ < ‖simPos1‖ ∧
    ‖simPos1‖ < ‖shiftedPeakLocation (Real.sqrt (simMuB / (0.5 * simMuB))) 1 simPos1‖ ∧
    ‖simPos1‖ < ‖shiftedPeakLocation (Real.sqrt (simMuB / (0.2 * simMuB))) 1 simPos1‖ ∧
    ‖simPos1‖ < ‖shiftedPeakLocation (Real.sqrt (simMuB / (0.1 * simMuB))) 1 simPos1‖ ∧
    ‖shiftedPeakLocation (Real.sqrt (simMuB / (2 * simMuB))) 1 simPos2‖ < ‖simPos2‖ ∧
    ‖simPos2‖ < ‖shiftedPeakLocation (Real.sqrt (simMuB / (0.1 * simMuB))) 1 simPos2‖ ∧
    shiftedPeakLocation (Real.sqrt (simMuB / (0.1 * simMuB))) 1 simPos1 ∉ simROI := by
  refine ⟨shiftedPeak_mu_eq simMuB_pos (one_mul simMuB) simPos1,
    norm_shiftedPeak_mu_lt simMuB_pos (by linarith [simMuB_pos]) simPos1_ne_zero,
    norm_shiftedPeak_mu_lt simMuB_pos (by linarith [simMuB_pos]) simPos1_ne_zero,
    norm_shiftedPeak_mu_gt (by positivity [simMuB_pos]) (by linarith [simMuB_pos]) simPos1_ne_zero,
    norm_shiftedPeak_mu_gt (by positivity [simMuB_pos]) (by linarith [simMuB_pos]) simPos1_ne_zero,
    norm_shiftedPeak_mu_gt (by positivity [simMuB_pos]) (by linarith [simMuB_pos]) simPos1_ne_zero,
    norm_shiftedPeak_mu_lt simMuB_pos (by linarith [simMuB_pos]) simPos2_ne_zero,
    norm_shiftedPeak_mu_gt (by positivity [simMuB_pos])
      (by linarith [simMuB_pos]) simPos2_ne_zero, ?_⟩
  rw [simROI_def, Metric.mem_ball, dist_zero_right, shiftedPeakLocation_def, div_one, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), not_lt,
    show simMuB / (0.1 * simMuB) = 10 by field_simp [simMuB_pos.ne']; norm_num, simROIRadius_def,
    ← sq_le_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [simPos1_zero, simPos1_one]; norm_num

/-! ### Example 4.2: Inaccurate background permittivity -/

/-- Exact complex wavenumber ratio `k_bw / k_aw` when only permittivity `ε_a` varies. -/
theorem principalWavenumber_div_eps {ω μ_b ε_b ε_a σ_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hεa : 0 < ε_a) (hσb : 0 ≤ σ_b) :
    principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b =
      Complex.sqrt ((((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) /
        (((ω * ε_a : ℝ) : ℂ) + I * (σ_b : ℂ))) := by
  rw [principalWavenumber_div_eq_sqrt_div hω hμb hμb hεb hεa hσb hσb,
    wavenumberSq_div_eq hω.ne', div_self (ofReal_ne_zero.mpr hμb.ne'), one_mul]

private theorem norm_linearLoss_sq (ω ε σ : ℝ) :
    ‖(((ω * ε : ℝ) : ℂ) + I * (σ : ℂ))‖ ^ 2 = (ω * ε) ^ 2 + σ ^ 2 := by
  rw [Complex.sq_norm, mul_comm I, Complex.normSq_add_mul_I]

/-- Exact norm-ratio characterization `< 1 ↔ ε_b < ε_a` for all `σ_b ≥ 0`. -/
theorem norm_principalWavenumber_div_eps_lt_one_iff {ω μ_b ε_b ε_a σ_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hεa : 0 < ε_a) (hσb : 0 ≤ σ_b) :
    ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b‖ < 1 ↔
      ε_b < ε_a := by
  rw [principalWavenumber_div_eps hω hμb hεb hεa hσb, norm_complex_sqrt, Real.sqrt_lt' one_pos,
    one_pow, norm_div, div_lt_one (norm_pos_iff.mpr (linearLoss_ne_zero hω hεa σ_b)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_linearLoss_sq, norm_linearLoss_sq,
    add_lt_add_iff_right, sq_lt_sq₀ (by positivity) (by positivity), mul_lt_mul_iff_right₀ hω]

/-- Exact norm-ratio characterization `1 < ‖k_bw / k_aw‖ ↔ ε_a < ε_b` for all `σ_b ≥ 0`. -/
theorem one_lt_norm_principalWavenumber_div_eps_iff {ω μ_b ε_b ε_a σ_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hεa : 0 < ε_a) (hσb : 0 ≤ σ_b) :
    1 < ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b‖ ↔
      ε_a < ε_b := by
  rw [principalWavenumber_div_eps hω hμb hεb hεa hσb, norm_complex_sqrt, Real.lt_sqrt zero_le_one,
    one_pow, norm_div, one_lt_div (norm_pos_iff.mpr (linearLoss_ne_zero hω hεa σ_b)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_linearLoss_sq, norm_linearLoss_sq,
    add_lt_add_iff_right, sq_lt_sq₀ (by positivity) (by positivity), mul_lt_mul_iff_right₀ hω]

/-- Lossless permittivity ratio (`σ_b = 0`) reduces exactly to `√(ε_b / ε_a)`. -/
theorem principalWavenumber_div_eps_zero {ω μ_b ε_b ε_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hεa : 0 < ε_a) :
    principalWavenumber ω μ_b ε_b 0 / principalWavenumber ω μ_b ε_a 0 =
      (Real.sqrt (ε_b / ε_a) : ℂ) := by
  rw [principalWavenumber_div_eps hω hμb hεb hεa le_rfl,
    show (((ω * ε_b : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ)) /
        (((ω * ε_a : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ)) = ((ε_b / ε_a : ℝ) : ℂ) by
      push_cast; simp only [mul_zero, add_zero]
      field_simp [ofReal_ne_zero.mpr hω.ne', ofReal_ne_zero.mpr hεa.ne']]
  exact complex_sqrt_ofReal_pos (div_pos hεb hεa)

/-- In the lossless approximation, `ε_a > ε_b` shifts the peak closer to the origin. -/
theorem norm_shiftedPeak_eps_lt {ε_b ε_a : ℝ} (hεb : 0 < ε_b) (hε : ε_b < ε_a)
    {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ‖shiftedPeakLocation (Real.sqrt (ε_b / ε_a)) 1 r_star‖ < ‖r_star‖ :=
  norm_shiftedPeak_sqrt_ratio_lt hεb hε hr

/-- In the lossless approximation, `ε_a < ε_b` shifts the peak farther from the origin. -/
theorem norm_shiftedPeak_eps_gt {ε_b ε_a : ℝ} (hεa : 0 < ε_a) (hε : ε_a < ε_b)
    {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ‖r_star‖ < ‖shiftedPeakLocation (Real.sqrt (ε_b / ε_a)) 1 r_star‖ :=
  norm_shiftedPeak_sqrt_ratio_gt hεa hε hr

/-- Quantitative low-loss perturbation bound for `k_bw / k_aw` when permittivity varies. -/
theorem norm_principalWavenumber_div_eps_sub_sqrt_le {ω μ_b ε_b ε_a σ_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hεa : 0 < ε_a) (hσb : 0 ≤ σ_b) :
    ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b -
        (Real.sqrt (ε_b / ε_a) : ℂ)‖ ≤
      Real.sqrt (ε_b / ε_a) * |σ_b / (ω * ε_b) - σ_b / (ω * ε_a)| := by
  set z := principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b
  set s := Real.sqrt (ε_b / ε_a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hεb hεa)
  have hz_re : 0 < z.re := complex_div_re_pos (principalWavenumber_re_pos hω hμb hεb σ_b)
    (principalWavenumber_im_nonneg hω hμb hσb) (principalWavenumber_re_pos hω hμb hεa σ_b)
    (principalWavenumber_im_nonneg hω hμb hσb)
  have hden_ne : (((ω * ε_a : ℝ) : ℂ) + I * (σ_b : ℂ)) ≠ 0 := linearLoss_ne_zero hω hεa σ_b
  have hsq_diff : z ^ 2 - (s : ℂ) ^ 2 = (I * (σ_b : ℂ) * (ω : ℂ) * ((ε_a - ε_b : ℝ) : ℂ)) /
      ((((ω * ε_a : ℝ) : ℂ) + I * (σ_b : ℂ)) * ((ω * ε_a : ℝ) : ℂ)) := by
    rw [show z = Complex.sqrt ((((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) /
        (((ω * ε_a : ℝ) : ℂ) + I * (σ_b : ℂ))) from
      principalWavenumber_div_eps hω hμb hεb hεa hσb, Complex.sq_sqrt,
      ← ofReal_pow, Real.sq_sqrt (div_pos hεb hεa).le, ofReal_div]
    push_cast at hden_ne ⊢
    field_simp [hden_ne, ofReal_ne_zero.mpr hω.ne', ofReal_ne_zero.mpr hεa.ne']; ring
  have hden_ge : ω * ε_a ≤ ‖(((ω * ε_a : ℝ) : ℂ) + I * (σ_b : ℂ))‖ := by
    simpa using Complex.re_le_norm (((ω * ε_a : ℝ) : ℂ) + I * (σ_b : ℂ))
  have hsq_bound : ‖z ^ 2 - (s : ℂ) ^ 2‖ ≤ σ_b * |ε_a - ε_b| / (ω * ε_a ^ 2) := by
    rw [hsq_diff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg hσb, Complex.norm_of_nonneg hω.le, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_of_nonneg (mul_pos hω hεa).le]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hden_ge (by positivity))).trans_eq
      (by field_simp [hω.ne', hεa.ne'])
  refine ((norm_sub_le_norm_sq_sub_div hz_re hs_pos).trans
    (div_le_div_of_nonneg_right hsq_bound hs_pos.le)).trans_eq ?_
  rw [show σ_b / (ω * ε_b) - σ_b / (ω * ε_a) = σ_b * (ε_a - ε_b) / (ω * ε_b * ε_a) by
    field_simp [hω.ne', hεb.ne', hεa.ne'], abs_div, abs_mul, abs_of_nonneg hσb,
    abs_of_pos (show 0 < ω * ε_b * ε_a by positivity), ← mul_div_assoc,
    div_eq_iff hs_pos.ne', eq_comm]
  calc s * (σ_b * |ε_a - ε_b|) / (ω * ε_b * ε_a) * s
      = (s * s) * (σ_b * |ε_a - ε_b|) / (ω * ε_b * ε_a) := by ring
    _ = (ε_b / ε_a) * (σ_b * |ε_a - ε_b|) / (ω * ε_b * ε_a) := by
          rw [Real.mul_self_sqrt (div_pos hεb hεa).le]
    _ = σ_b * |ε_a - ε_b| / (ω * ε_a ^ 2) := by field_simp [hω.ne', hεb.ne', hεa.ne']

/-- As `σ_b → 0⁺`, `k_bw / k_aw` converges to the lossless ratio `√(ε_b / ε_a)`. -/
theorem tendsto_principalWavenumber_div_eps {ω μ_b ε_b ε_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hεa : 0 < ε_a) :
    Tendsto
      (fun σ_b ↦ principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b)
      (𝓝[>] 0) (𝓝 (Real.sqrt (ε_b / ε_a) : ℂ)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  set C : ℝ := Real.sqrt (ε_b / ε_a) * |1 / (ω * ε_b) - 1 / (ω * ε_a)| + 1
  have hC : 0 < C := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hC)] with σ_b hσ_mem
  have hfactor : Real.sqrt (ε_b / ε_a) * |σ_b / (ω * ε_b) - σ_b / (ω * ε_a)| =
      σ_b * (Real.sqrt (ε_b / ε_a) * |1 / (ω * ε_b) - 1 / (ω * ε_a)|) := by
    rw [show σ_b / (ω * ε_b) - σ_b / (ω * ε_a) = σ_b * (1 / (ω * ε_b) - 1 / (ω * ε_a)) by ring,
      abs_mul, abs_of_pos hσ_mem.1]; ring
  rw [dist_eq_norm]
  calc ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_a σ_b -
          (Real.sqrt (ε_b / ε_a) : ℂ)‖
      ≤ σ_b * (Real.sqrt (ε_b / ε_a) * |1 / (ω * ε_b) - 1 / (ω * ε_a)|) := by
        linarith [norm_principalWavenumber_div_eps_sub_sqrt_le hω hμb hεb hεa hσ_mem.1.le, hfactor]
    _ < σ_b * C := mul_lt_mul_of_pos_left (lt_add_one _) hσ_mem.1
    _ < (δ / C) * C := mul_lt_mul_of_pos_right hσ_mem.2 hC
    _ = δ := div_mul_cancel₀ δ hC.ne'

/-- Simulation witness checks for inaccurate permittivity ratios `{1, 2, 10, 0.5, 0.2, 0.1}`. -/
theorem sim_example_eps_witnesses :
    ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB (2 * simEpsB) simSigmaB‖ < 1 ∧
    ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB (10 * simEpsB) simSigmaB‖ < 1 ∧
    1 < ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB (0.5 * simEpsB) simSigmaB‖ ∧
    1 < ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB (0.2 * simEpsB) simSigmaB‖ ∧
    1 < ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB (0.1 * simEpsB) simSigmaB‖ :=
  ⟨(norm_principalWavenumber_div_eps_lt_one_iff simOmega_pos simMuB_pos simEpsB_pos
      (by positivity [simEpsB_pos]) simSigmaB_nonneg).mpr (by linarith [simEpsB_pos]),
    (norm_principalWavenumber_div_eps_lt_one_iff simOmega_pos simMuB_pos simEpsB_pos
      (by positivity [simEpsB_pos]) simSigmaB_nonneg).mpr (by linarith [simEpsB_pos]),
    (one_lt_norm_principalWavenumber_div_eps_iff simOmega_pos simMuB_pos simEpsB_pos
      (by positivity [simEpsB_pos]) simSigmaB_nonneg).mpr (by linarith [simEpsB_pos]),
    (one_lt_norm_principalWavenumber_div_eps_iff simOmega_pos simMuB_pos simEpsB_pos
      (by positivity [simEpsB_pos]) simSigmaB_nonneg).mpr (by linarith [simEpsB_pos]),
    (one_lt_norm_principalWavenumber_div_eps_iff simOmega_pos simMuB_pos simEpsB_pos
      (by positivity [simEpsB_pos]) simSigmaB_nonneg).mpr (by linarith [simEpsB_pos])⟩

/-! ### Example 4.3: Inaccurate background conductivity -/

/-- Canonical embedding of a real 2D spatial vector into `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def toComplexPlane (r : PlaneVec) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (r i : ℂ)
/-- Unfolding formula for `toComplexPlane`. -/
theorem toComplexPlane_def (r : PlaneVec) :
    toComplexPlane r = WithLp.toLp 2 fun i ↦ (r i : ℂ) := by rfl
/-- Coordinate evaluation of `toComplexPlane`. -/
@[simp] theorem toComplexPlane_apply (r : PlaneVec) (i : Fin 2) :
    toComplexPlane r i = (r i : ℂ) := by rfl

/-- `toComplexPlane` preserves the Euclidean norm. -/
@[simp] theorem norm_toComplexPlane (r : PlaneVec) : ‖toComplexPlane r‖ = ‖r‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [Complex.norm_real]

/-- Exact complex wavenumber ratio `k_bw / k_aw` when only conductivity `σ_a` varies. -/
theorem principalWavenumber_div_sigma {ω μ_b ε_b σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) (hσa : 0 ≤ σ_a) :
    principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a =
      Complex.sqrt ((((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) /
        (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ))) := by
  rw [principalWavenumber_div_eq_sqrt_div hω hμb hμb hεb hεb hσb hσa,
    wavenumberSq_div_eq hω.ne', div_self (ofReal_ne_zero.mpr hμb.ne'), one_mul]

/-- Quantitative low-loss bound showing `‖k_bw / k_aw - 1‖ ≤ |σ_b - σ_a| / (ω ε_b)`. -/
theorem norm_principalWavenumber_div_sigma_sub_one_le {ω μ_b ε_b σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) (hσa : 0 ≤ σ_a) :
    ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a - 1‖ ≤
      |σ_b - σ_a| / (ω * ε_b) := by
  set z := principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a
  have hz_re : 0 < z.re := complex_div_re_pos (principalWavenumber_re_pos hω hμb hεb σ_b)
    (principalWavenumber_im_nonneg hω hμb hσb) (principalWavenumber_re_pos hω hμb hεb σ_a)
    (principalWavenumber_im_nonneg hω hμb hσa)
  have hden_ne : (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ)) ≠ 0 := linearLoss_ne_zero hω hεb σ_a
  have hsq_diff :
      z ^ 2 - 1 = (I * ((σ_b - σ_a : ℝ) : ℂ)) / (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ)) := by
    rw [show z = Complex.sqrt ((((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) /
        (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ))) from
      principalWavenumber_div_sigma hω hμb hεb hσb hσa, Complex.sq_sqrt]
    push_cast at hden_ne ⊢; field_simp [hden_ne]; ring
  have hden_ge : ω * ε_b ≤ ‖(((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ))‖ := by
    simpa using Complex.re_le_norm (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ))
  have hle : ‖z - 1‖ ≤ ‖z ^ 2 - 1‖ := by
    simpa using norm_sub_le_norm_sq_sub_div hz_re one_pos
  refine hle.trans ?_
  rw [hsq_diff, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr

/-- As `(σ_b, σ_a) → (0, 0)` within `[0, ∞) × [0, ∞)`, `k_bw / k_aw` converges to `1`. -/
theorem tendsto_principalWavenumber_div_sigma {ω μ_b ε_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        principalWavenumber ω μ_b ε_b p.1 / principalWavenumber ω μ_b ε_b p.2)
      (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hωε : 0 < ω * ε_b := mul_pos hω hεb
  have hball : (Metric.ball (0 : ℝ) (δ * (ω * ε_b) / 2)) ×ˢ
      (Metric.ball (0 : ℝ) (δ * (ω * ε_b) / 2)) ∈ 𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0) := by
    refine nhdsWithin_le_nhds ?_; rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 (by positivity))
      (Metric.ball_mem_nhds 0 (by positivity))
  filter_upwards [self_mem_nhdsWithin, hball] with p hp_nonneg hp_ball
  have h1 : |p.1| < δ * (ω * ε_b) / 2 := by simpa [Real.dist_eq] using hp_ball.1
  have h2 : |p.2| < δ * (ω * ε_b) / 2 := by simpa [Real.dist_eq] using hp_ball.2
  rw [dist_eq_norm]
  calc ‖principalWavenumber ω μ_b ε_b p.1 / principalWavenumber ω μ_b ε_b p.2 - 1‖
      ≤ |p.1 - p.2| / (ω * ε_b) :=
        norm_principalWavenumber_div_sigma_sub_one_le hω hμb hεb hp_nonneg.1 hp_nonneg.2
    _ < (δ * (ω * ε_b)) / (ω * ε_b) := by
        gcongr; exact (abs_sub p.1 p.2).trans_lt (by linarith)
    _ = δ := mul_div_cancel_right₀ δ hωε.ne'

/-- Almost no location shift in `EuclideanSpace ℂ (Fin 2)` when `σ_b, σ_a → 0`. -/
theorem tendsto_smul_toComplexPlane_sigma {ω μ_b ε_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (r_star : PlaneVec) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (principalWavenumber ω μ_b ε_b p.1 / principalWavenumber ω μ_b ε_b p.2) •
          toComplexPlane r_star)
      (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0)) (𝓝 (toComplexPlane r_star)) := by
  simpa only [one_smul] using
    (tendsto_principalWavenumber_div_sigma hω hμb hεb).smul_const (toComplexPlane r_star)

/-- Almost no shift of the real-part peak `shiftedPeakLocation (Re (k_bw / k_aw)) 1 r_star`
when `σ_b, σ_a → 0`. -/
theorem tendsto_shiftedPeak_re_sigma {ω μ_b ε_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (r_star : PlaneVec) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        shiftedPeakLocation
          (principalWavenumber ω μ_b ε_b p.1 / principalWavenumber ω μ_b ε_b p.2).re 1 r_star)
      (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0)) (𝓝 r_star) := by
  have hre : Tendsto
      (fun p : ℝ × ℝ ↦
        (principalWavenumber ω μ_b ε_b p.1 / principalWavenumber ω μ_b ε_b p.2).re)
      (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (0, 0)) (𝓝 1) := by
    simpa [Function.comp_def, one_re] using
      (Complex.continuous_re.continuousAt (x := (1 : ℂ))).tendsto.comp
        (tendsto_principalWavenumber_div_sigma hω hμb hεb)
  simpa only [shiftedPeakLocation_def, div_one, one_smul] using hre.smul_const r_star

/-- Whenever `σ_a ≠ σ_b`, the wavenumber ratio `k_bw / k_aw` has nonzero imaginary part. -/
theorem principalWavenumber_div_sigma_im_ne_zero {ω μ_b ε_b σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) (hσa : 0 ≤ σ_a)
    (hne : σ_a ≠ σ_b) :
    (principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a).im ≠ 0 := by
  set z := principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a
  intro him
  have hsq_im : (z ^ 2).im = 0 := by rw [sq, Complex.mul_im, him]; ring
  rw [show z ^ 2 = (((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) /
      (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ)) by
    rw [show z = Complex.sqrt ((((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)) /
        (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ))) from
      principalWavenumber_div_sigma hω hμb hεb hσb hσa, Complex.sq_sqrt], Complex.div_im] at hsq_im
  have hnsq : 0 < Complex.normSq (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ)) := by
    rw [mul_comm I, Complex.normSq_add_mul_I]; positivity
  have hnum : (((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)).im *
      (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ)).re -
      (((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)).re *
        (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ)).im = ω * ε_b * (σ_b - σ_a) := by simp; ring
  rw [← sub_div, hnum, div_eq_zero_iff] at hsq_im
  rcases hsq_im with h | h
  · exact hne (eq_of_sub_eq_zero (by nlinarith [mul_pos hω hεb])).symm
  · linarith

/-- No real scalar multiple of `k_aw(σ_a)` can equal `k_bw(σ_b)` when `σ_a ≠ σ_b`. -/
theorem no_real_multiple_principalWavenumber_sigma {ω μ_b ε_b σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) (hσa : 0 ≤ σ_a)
    (hne : σ_a ≠ σ_b) (t : ℝ) :
    (t : ℂ) * principalWavenumber ω μ_b ε_b σ_a ≠ principalWavenumber ω μ_b ε_b σ_b := fun heq ↦
  principalWavenumber_div_sigma_im_ne_zero hω hμb hεb hσb hσa hne
    (by rw [(div_eq_iff (principalWavenumber_ne_zero hω hμb hεb σ_a)).mpr heq.symm, ofReal_im])

/-- Explicit lower bound on `‖k_aw r - k_bw r_star‖` via the imaginary part of `k_bw / k_aw`. -/
theorem norm_wavenumber_smul_sub_ge {ω μ_b ε_b σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (r_star r : PlaneVec) :
    ‖principalWavenumber ω μ_b ε_b σ_a‖ *
        |(principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a).im| *
        ‖r_star‖ ≤
      ‖principalWavenumber ω μ_b ε_b σ_a • toComplexPlane r -
        principalWavenumber ω μ_b ε_b σ_b • toComplexPlane r_star‖ := by
  set ka := principalWavenumber ω μ_b ε_b σ_a
  set kb := principalWavenumber ω μ_b ε_b σ_b
  have hka_ne : ka ≠ 0 := principalWavenumber_ne_zero hω hμb hεb σ_a
  have hfact : ka • toComplexPlane r - kb • toComplexPlane r_star =
      ka • (toComplexPlane r - (kb / ka) • toComplexPlane r_star) := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_div_cancel₀ _ hka_ne]
  rw [hfact, norm_smul, mul_assoc]; gcongr
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, sq_abs]
  conv_lhs => rw [EuclideanSpace.real_norm_sq_eq]
  conv_rhs => rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have him_eq : (toComplexPlane r i - ((kb / ka) • toComplexPlane r_star) i).im =
      -((kb / ka).im * r_star i) := by
    simp only [PiLp.smul_apply, smul_eq_mul, toComplexPlane_apply, sub_im, ofReal_im,
      mul_im, ofReal_re, mul_zero, zero_sub]; ring
  rw [show (kb / ka).im ^ 2 * r_star i ^ 2 =
      ((toComplexPlane r i - ((kb / ka) • toComplexPlane r_star) i).im) ^ 2 by
      rw [him_eq, neg_sq, mul_pow], PiLp.sub_apply, ← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_im_le_norm _)

/-- Whenever `σ_a ≠ σ_b` and `r_star ≠ 0`, `‖k_aw r - k_bw r_star‖` is uniformly bounded away
from zero across all search points `r : PlaneVec`. -/
theorem exists_pos_norm_wavenumber_smul_sub_ge {ω μ_b ε_b σ_b σ_a : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) (hσa : 0 ≤ σ_a)
    (hne : σ_a ≠ σ_b) {r_star : PlaneVec} (hr : r_star ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : PlaneVec,
      c ≤ ‖principalWavenumber ω μ_b ε_b σ_a • toComplexPlane r -
        principalWavenumber ω μ_b ε_b σ_b • toComplexPlane r_star‖ :=
  ⟨_, mul_pos (mul_pos (norm_pos_iff.mpr (principalWavenumber_ne_zero hω hμb hεb σ_a))
    (abs_pos.mpr (principalWavenumber_div_sigma_im_ne_zero hω hμb hεb hσb hσa hne)))
    (norm_pos_iff.mpr hr), fun r ↦ norm_wavenumber_smul_sub_ge hω hμb hεb r_star r⟩

/-- As the applied conductivity `σ_a → ∞`, the wavenumber ratio magnitude `‖k_bw / k_aw‖ → 0`. -/
theorem tendsto_norm_principalWavenumber_div_sigma_atTop {ω μ_b ε_b σ_b : ℝ}
    (hω : 0 < ω) (hμb : 0 < μ_b) (hεb : 0 < ε_b) (hσb : 0 ≤ σ_b) :
    Tendsto
      (fun σ_a ↦ ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a‖)
      atTop (𝓝 0) := by
  set M : ℝ := ‖((ω * ε_b : ℝ) : ℂ) + I * (σ_b : ℂ)‖
  have hbound : ∀ᶠ σ_a : ℝ in atTop,
      ‖principalWavenumber ω μ_b ε_b σ_b / principalWavenumber ω μ_b ε_b σ_a‖ ≤
        Real.sqrt (M / σ_a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ_a hσa
    rw [principalWavenumber_div_sigma hω hμb hεb hσb hσa.le, norm_complex_sqrt, norm_div]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (norm_nonneg _) hσa ?_)
    simpa [abs_of_pos hσa] using Complex.abs_im_le_norm (((ω * ε_b : ℝ) : ℂ) + I * (σ_a : ℂ))
  have hlim : Tendsto (fun σ_a : ℝ ↦ Real.sqrt (M / σ_a)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- Simulation witness checks for inaccurate conductivity in low-loss and large-`σ_a` regimes. -/
theorem sim_example_sigma_witnesses :
    ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB simEpsB (0.1 * simSigmaB) - 1‖ < 0.2 ∧
    ‖principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB simEpsB (0.2 * simSigmaB) - 1‖ < 0.2 ∧
    (principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB simEpsB (2 * simSigmaB)).im ≠ 0 ∧
    (principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB simEpsB (10 * simSigmaB)).im ≠ 0 ∧
    (principalWavenumber simOmega simMuB simEpsB simSigmaB /
        principalWavenumber simOmega simMuB simEpsB (20 * simSigmaB)).im ≠ 0 := by
  have hωε : 0 < simOmega * simEpsB := mul_pos simOmega_pos simEpsB_pos
  have h1 : |simSigmaB - 0.1 * simSigmaB| / (simOmega * simEpsB) < 0.2 := by
    rw [show simSigmaB - 0.1 * simSigmaB = 0.9 * simSigmaB by ring,
      abs_of_nonneg (by positivity [simSigmaB_nonneg]), div_lt_iff₀ hωε]
    linarith [sim_lowLoss_strong]
  have h2 : |simSigmaB - 0.2 * simSigmaB| / (simOmega * simEpsB) < 0.2 := by
    rw [show simSigmaB - 0.2 * simSigmaB = 0.8 * simSigmaB by ring,
      abs_of_nonneg (by positivity [simSigmaB_nonneg]), div_lt_iff₀ hωε]
    linarith [sim_lowLoss_strong]
  refine ⟨(norm_principalWavenumber_div_sigma_sub_one_le simOmega_pos simMuB_pos simEpsB_pos
      simSigmaB_nonneg (by positivity [simSigmaB_nonneg])).trans_lt h1,
    (norm_principalWavenumber_div_sigma_sub_one_le simOmega_pos simMuB_pos simEpsB_pos
      simSigmaB_nonneg (by positivity [simSigmaB_nonneg])).trans_lt h2,
    principalWavenumber_div_sigma_im_ne_zero simOmega_pos simMuB_pos simEpsB_pos
      simSigmaB_nonneg (by positivity [simSigmaB_nonneg]) (by rw [simSigmaB_def]; norm_num),
    principalWavenumber_div_sigma_im_ne_zero simOmega_pos simMuB_pos simEpsB_pos
      simSigmaB_nonneg (by positivity [simSigmaB_nonneg]) (by rw [simSigmaB_def]; norm_num),
    principalWavenumber_div_sigma_im_ne_zero simOmega_pos simMuB_pos simEpsB_pos
      simSigmaB_nonneg (by positivity [simSigmaB_nonneg]) (by rw [simSigmaB_def]; norm_num)⟩

end Papers.arxiv_2307_05331
