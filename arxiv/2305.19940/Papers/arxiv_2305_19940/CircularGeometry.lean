module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.OptimalDesign.BayesianLinear
public import Papers.arxiv_2305_19940.MeasurementModel

import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Two-Dimensional Circular Magnetorelaxometry Geometry, Scaling Invariances, and Gaussian RBF Priors

Formalizes Section 6 (`\label{sec:numerics}`, *Numerical experiments*) and Section 4.1 ROI / $L^2$
error targets of Helin, Hyvönen, Maaninen, and Puska, *Bayesian design of measurements for
magnetorelaxometry imaging* (`arXiv:2305.19940`), building on
`Papers.arxiv_2305_19940.MeasurementModel` and
`PaperLib.Statistics.OptimalDesign.BayesianLinear`.

## Main declarations

* Circular 2D domain, equiangular sensors, and angular dipole parametrization:
  `planarDiskDomain`,
  `unitCircleVec`,
  `equiangularSensorPos`,
  `equiangularSensorDir`,
  `angularActivation`,
  `angularDesignVec`,
  `equidistantOutwardVec`,
  `circularStackedMatrix`,
  `circularStackedMatrix_eq_stackedObsMatrix`.
* Isotropic noise, ROI weights, posterior covariance, smoothness, periodicity, and global optima:
  `isotropicNoiseCov`,
  `posDef_isotropicNoiseCov`,
  `roiDiagMatrix`,
  `expectedL2ROIError`,
  `leftHalfDiskROI`,
  `circularPostCov`,
  `contDiff_circularStackedMatrix`,
  `contDiff_circularPostCov`,
  `exists_isMinOn_bayesAOptCriterion_circularPostCov`,
  `exists_isMinOn_bayesDOptCriterion_circularPostCov`.
* Orientation-reversal invariance, outward post-processing, and Remark 6.1 scaling laws:
  `circularPostCov_orient_add_pi`,
  `orientOutward`,
  `bayesLinearPostCov_mrxiStackedMatrix_orientOutward`,
  `circularPostCov_mul_omega_abs_eta`,
  `circularStackedMatrix_spatial_dilation`,
  `circularPostCov_spatial_dilation`.
* Gaussian RBF prior covariance and scaled information gain / Erratum #2 disproof:
  `gaussianRBFCov`,
  `posDef_gaussianRBFCov`,
  `posDef_gaussianRBFCov_iff`,
  `integral_klDiv_eq_bayesExpectedInfoGain_circularPostCov`,
  `erratum_self_referential_scaled_d_opt_iff_const`,
  `erratum_scaled_d_optimal_self_reference_disproof`.

## Source correspondence

Corresponds to `mrxi_opt.tex`, Section 4.1 (lines 343–363) and
Section 6 (`\label{sec:numerics}`, lines 484–652):
* `\label{eq:Aoptimal}`, `\label{eq:Doptimal}` (lines 343–363):
  `roiDiagMatrix`, `roiDiagMatrix_univ`, `bayesAOptCriterion_roiDiagMatrix`, `expectedL2ROIError`,
  `expectedL2ROIError_planarDiskDomain`.
* Lines 486–495: `planarDiskDomain`, `unitCircleVec`, `equiangularSensorPos`,
  `equiangularSensorDir`, `angularActivation`, `angularDesignVec`, `circularStackedMatrix`,
  `isotropicNoiseCov`, `circularPostCov`, `contDiff_circularStackedMatrix`,
  `contDiff_circularPostCov`, `contDiff_bayesAOptCriterion_circularPostCov`,
  `contDiff_bayesDOptCriterion_circularPostCov`, `circularPostCov_add_two_pi_single`,
  `exists_isMinOn_bayesAOptCriterion_circularPostCov`,
  `exists_isMinOn_bayesDOptCriterion_circularPostCov`, `circularPostCov_orient_add_pi`,
  `orientOutward`, `bayesLinearPostCov_mrxiStackedMatrix_orientOutward`.
* Lines 496–499 (Remark 6.1): `circularStackedMatrix_mul_omega`,
  `circularPostCov_mul_omega_abs_eta`, `circularStackedMatrix_spatial_dilation`,
  `circularPostCov_spatial_dilation`, `gaussianRBFCov_smul_pos`.
* `\label{eq:prior_cov}` (lines 504–508): `gaussianRBFCov`, `isSymm_gaussianRBFCov`,
  `gaussianRBFCov_diag`, `posDef_gaussianRBFCov`, `posDef_gaussianRBFCov_iff`.
* Lines 516–521 and 541–559: `equidistantOutwardVec`, `leftHalfDiskROI`,
  `bayesExpectedInfoGain_circularPostCov_nonneg`,
  `integral_klDiv_eq_bayesExpectedInfoGain_circularPostCov`.

## Formalization Notes

* **Erratum #2 (`mrxi_opt.tex`, Section 6.1.1, lines 517–520)**:
  The unnumbered display equation prints
  $\tilde{\Psi}_{\mathrm{D}}(\xi) =
  \frac{1}{2}(\log(\det \Gamma_0) - \tilde{\Psi}_{\mathrm{D}}(\xi))$
  with $\tilde{\Psi}_{\mathrm{D}}(\xi)$ repeated on the right-hand side instead of
  $\Psi_{\mathrm{D}}(\xi) = \log(\det \Sigma(\xi))$. Solving the literal equation forces the
  constant $\tilde{\Psi}_{\mathrm{D}}(\xi) = \frac{1}{3}\log(\det \Gamma_0)$
  (`erratum_self_referential_scaled_d_opt_iff_const`), which is refuted on multi-pixel 2D circular
  MRXI setups with Gaussian RBF prior $\Gamma_0$ both by strict sign mismatch at $\gamma = 1$ and by
  strict $\xi$-variation (`erratum_scaled_d_optimal_self_reference_disproof`). Replacing the
  right-hand $\tilde{\Psi}_{\mathrm{D}}(\xi)$ by $\Psi_{\mathrm{D}}(\xi)$ yields
  `ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ)`, matching the
  expected KL divergence (`integral_klDiv_eq_bayesExpectedInfoGain_circularPostCov`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19940

open Electromagnetism Filter Function InnerProductSpace MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise MatrixOrder NNReal
  RealInnerProductSpace

/-! ### 1. 2D Disk Domain, Equiangular Sensor Ring, and Angular Dipole Parametrization -/

section CircularParametrization

/-- Two-dimensional circular imaging domain $\Omega = B(0, \rho) \subset \mathbb{R}^2$ centered at
the origin with radius $\rho$. -/
def planarDiskDomain (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 ρ
theorem planarDiskDomain_def (ρ : ℝ) : planarDiskDomain ρ = Metric.ball 0 ρ := rfl
@[simp, grind =] theorem mem_planarDiskDomain_iff {ρ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ planarDiskDomain ρ ↔ ‖y‖ < ρ := by simp [planarDiskDomain_def]
/-- Measurability of `planarDiskDomain ρ`. -/
theorem measurableSet_planarDiskDomain (ρ : ℝ) : MeasurableSet (planarDiskDomain ρ) :=
  measurableSet_ball
/-- Boundedness of `planarDiskDomain ρ`. -/
theorem isBounded_planarDiskDomain (ρ : ℝ) : Bornology.IsBounded (planarDiskDomain ρ) :=
  Metric.isBounded_ball
/-- For `0 < ρ`, `closure (planarDiskDomain ρ)` equals `Metric.closedBall 0 ρ`. -/
theorem closure_planarDiskDomain_eq {ρ : ℝ} (hρ : 0 < ρ) :
    closure (planarDiskDomain ρ) = Metric.closedBall 0 ρ := closure_ball 0 hρ.ne'
/-- Membership in `closure (planarDiskDomain ρ)` (`0 < ρ`) is equivalent to `‖y‖ ≤ ρ`. -/
theorem mem_closure_planarDiskDomain_iff {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ closure (planarDiskDomain ρ) ↔ ‖y‖ ≤ ρ := by
  rw [closure_planarDiskDomain_eq hρ, Metric.mem_closedBall, dist_zero_right]
/-- Finiteness guard `volume (planarDiskDomain ρ) ≠ ⊤` for the Lebesgue area of $\Omega$. -/
theorem volume_planarDiskDomain_ne_top (ρ : ℝ) : volume (planarDiskDomain ρ) ≠ ⊤ :=
  (isBounded_planarDiskDomain ρ).measure_lt_top.ne
/-- Exact 2D Lebesgue area $|\Omega| = \pi \rho^2$ of `planarDiskDomain ρ` (`0 ≤ ρ`). -/
theorem volume_real_planarDiskDomain {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (planarDiskDomain ρ) = Real.pi * ρ ^ 2 := by
  rw [Measure.real, planarDiskDomain_def, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Two-dimensional unit circle vector $(\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]
theorem unitCircleVec_def (θ : ℝ) : unitCircleVec θ = !₂[Real.cos θ, Real.sin θ] := rfl
@[simp, grind =] theorem unitCircleVec_apply_zero (θ : ℝ) : unitCircleVec θ 0 = Real.cos θ := rfl
@[simp, grind =] theorem unitCircleVec_apply_one (θ : ℝ) : unitCircleVec θ 1 = Real.sin θ := rfl
@[simp] theorem norm_unitCircleVec (θ : ℝ) : ‖unitCircleVec θ‖ = 1 := by
  have hsq : ‖unitCircleVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitCircleVec θ)]
/-- Inner product `⟪unitCircleVec θ, unitCircleVec φ⟫_ℝ = Real.cos (θ - φ)`. -/
theorem inner_unitCircleVec (θ φ : ℝ) :
    ⟪unitCircleVec θ, unitCircleVec φ⟫_ℝ = Real.cos (θ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [unitCircleVec_apply_zero, unitCircleVec_apply_one, RCLike.inner_apply,
    RCLike.conj_to_real]; ring
@[simp] theorem unitCircleVec_add_two_pi (θ : ℝ) :
    unitCircleVec (θ + 2 * Real.pi) = unitCircleVec θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
/-- Integer-multiple `2π`-periodicity of `unitCircleVec`. -/
theorem unitCircleVec_add_int_mul_two_pi (θ : ℝ) (n : ℤ) :
    unitCircleVec (θ + (n : ℝ) * (2 * Real.pi)) = unitCircleVec θ := by
  have hper : Function.Periodic unitCircleVec (2 * Real.pi) := unitCircleVec_add_two_pi
  simpa using hper.int_mul n θ
@[simp] theorem unitCircleVec_add_pi (θ : ℝ) : unitCircleVec (θ + Real.pi) = -unitCircleVec θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `unitCircleVec : ℝ → ℝ²`. -/
theorem contDiff_unitCircleVec : ContDiff ℝ ⊤ unitCircleVec := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hfun : unitCircleVec =
      e ∘ fun θ : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then Real.cos θ else Real.sin θ := by
    ext θ i; fin_cases i <;> rfl
  rw [hfun]; refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using Real.contDiff_cos
  · simpa using Real.contDiff_sin

/-- Position $s_i = 1.1\rho\,(\cos(2\pi i / N_s), \sin(2\pi i / N_s))$ of the $i$-th equiangular
sensor on the measurement circle of radius $1.1\rho$. -/
def equiangularSensorPos (Ns : ℕ) (ρ : ℝ) (i : Fin Ns) : EuclideanSpace ℝ (Fin 2) :=
  ((11 / 10 : ℝ) * ρ) • unitCircleVec (2 * Real.pi * (i : ℝ) / Ns)
theorem equiangularSensorPos_def (Ns : ℕ) (ρ : ℝ) (i : Fin Ns) :
    equiangularSensorPos Ns ρ i =
      ((11 / 10 : ℝ) * ρ) • unitCircleVec (2 * Real.pi * (i : ℝ) / Ns) := rfl
/-- Unit inward orientation $\sigma_i = -(\cos(2\pi i / N_s), \sin(2\pi i / N_s))$ of the $i$-th
equiangular sensor pointing toward the origin. -/
def equiangularSensorDir (Ns : ℕ) (i : Fin Ns) : EuclideanSpace ℝ (Fin 2) :=
  -unitCircleVec (2 * Real.pi * (i : ℝ) / Ns)
theorem equiangularSensorDir_def (Ns : ℕ) (i : Fin Ns) :
    equiangularSensorDir Ns i = -unitCircleVec (2 * Real.pi * (i : ℝ) / Ns) := rfl
@[simp] theorem norm_equiangularSensorDir (Ns : ℕ) (i : Fin Ns) :
    ‖equiangularSensorDir Ns i‖ = 1 := by
  rw [equiangularSensorDir_def, norm_neg, norm_unitCircleVec]
/-- Each equiangular sensor lies on the circle of radius `1.1 * ρ` for `0 ≤ ρ`. -/
theorem norm_equiangularSensorPos (Ns : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin Ns) :
    ‖equiangularSensorPos Ns ρ i‖ = (11 / 10 : ℝ) * ρ := by
  rw [equiangularSensorPos_def, norm_smul, norm_unitCircleVec, mul_one,
    Real.norm_of_nonneg (by positivity)]
/-- Each equiangular sensor position is `-((11 / 10) * ρ)` times its inward unit direction. -/
theorem equiangularSensorPos_eq_neg_smul_dir (Ns : ℕ) (ρ : ℝ) (i : Fin Ns) :
    equiangularSensorPos Ns ρ i = -((11 / 10 : ℝ) * ρ) • equiangularSensorDir Ns i := by
  simp [equiangularSensorPos_def, equiangularSensorDir_def]
/-- Linear scaling of `equiangularSensorPos` in the domain radius `ρ`. -/
theorem equiangularSensorPos_mul (Ns : ℕ) (c ρ : ℝ) (i : Fin Ns) :
    equiangularSensorPos Ns (c * ρ) i = c • equiangularSensorPos Ns ρ i := by
  rw [equiangularSensorPos_def, equiangularSensorPos_def, smul_smul]; congr 1; ring

/-- Single-activation angular parametrization mapping `(θ, φ) ∈ ℝ²` to dipole position
`1.1 ρ (cos θ, sin θ)` and unit dipole moment `(cos φ, sin φ)`. -/
def angularActivation (ρ θ φ : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (((11 / 10 : ℝ) * ρ) • unitCircleVec θ, unitCircleVec φ)
theorem angularActivation_def (ρ θ φ : ℝ) :
    angularActivation ρ θ φ = (((11 / 10 : ℝ) * ρ) • unitCircleVec θ, unitCircleVec φ) := rfl
@[simp, grind =] theorem angularActivation_fst (ρ θ φ : ℝ) :
    (angularActivation ρ θ φ).1 = ((11 / 10 : ℝ) * ρ) • unitCircleVec θ := rfl
@[simp, grind =] theorem angularActivation_snd (ρ θ φ : ℝ) :
    (angularActivation ρ θ φ).2 = unitCircleVec φ := rfl

/-- Even coordinate index `2 * m` storing the angular position of activation `m` in `ξ ∈
ℝ^{2k}`. -/
def angularPosIdx {k : ℕ} (m : Fin k) : Fin (2 * k) := ⟨2 * m.1, by omega⟩
/-- Odd coordinate index `2 * m + 1` storing the angular orientation of activation `m`. -/
def angularOrientIdx {k : ℕ} (m : Fin k) : Fin (2 * k) := ⟨2 * m.1 + 1, by omega⟩
@[simp] theorem angularPosIdx_ne_angularOrientIdx {k : ℕ} (m r : Fin k) :
    angularPosIdx m ≠ angularOrientIdx r := by
  intro h; have hv := congrArg Fin.val h; dsimp [angularPosIdx, angularOrientIdx] at hv; omega

/-- Concatenated $k$-activation angular parametrization mapping `ξ : EuclideanSpace ℝ (Fin (2 *
k))` to `k` dipole pairs `(a_m, α_m)` on the circle of radius `1.1 * ρ`. -/
def angularDesignVec {k : ℕ} (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  fun m ↦ angularActivation ρ (ξ ⟨2 * m.1, by omega⟩) (ξ ⟨2 * m.1 + 1, by omega⟩)
theorem angularDesignVec_def {k : ℕ} (ρ : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    angularDesignVec ρ ξ =
      fun m ↦ angularActivation ρ (ξ ⟨2 * m.1, by omega⟩) (ξ ⟨2 * m.1 + 1, by omega⟩) := rfl
@[simp, grind =] theorem angularDesignVec_apply {k : ℕ} (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (m : Fin k) :
    angularDesignVec ρ ξ m =
      angularActivation ρ (ξ ⟨2 * m.1, by omega⟩) (ξ ⟨2 * m.1 + 1, by omega⟩) := rfl
/-- Reference decision vector placing `k` activations equiangularly around $\Omega$ and pointing
radially away from the origin (Section 6.1–6.2, lines 519, 558, and 584). -/
def equidistantOutwardVec (k : ℕ) : EuclideanSpace ℝ (Fin (2 * k)) :=
  WithLp.toLp 2 fun l : Fin (2 * k) ↦ 2 * Real.pi * ((l.1 / 2 : ℕ) : ℝ) / k
theorem equidistantOutwardVec_def (k : ℕ) :
    equidistantOutwardVec k =
      WithLp.toLp 2 fun l : Fin (2 * k) ↦ 2 * Real.pi * ((l.1 / 2 : ℕ) : ℝ) / k := rfl
/-- At `equidistantOutwardVec k`, activation `m` sits at angle `2π m / k` and points radially
outward along the same angle. -/
theorem angularDesignVec_equidistantOutwardVec {k : ℕ} (ρ : ℝ) (m : Fin k) :
    angularDesignVec ρ (equidistantOutwardVec k) m =
      angularActivation ρ (2 * Real.pi * (m : ℝ) / k) (2 * Real.pi * (m : ℝ) / k) := by
  have h0 : (2 * m.1) / 2 = m.1 := by omega
  have h1 : (2 * m.1 + 1) / 2 = m.1 := by omega
  simp [angularDesignVec_apply, equidistantOutwardVec_def, h0, h1]
/-- Smoothness `ContDiff ℝ ⊤` of `ξ ↦ angularDesignVec ρ ξ m`. -/
theorem contDiff_angularDesignVec_apply {k : ℕ} (ρ : ℝ) (m : Fin k) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦ angularDesignVec ρ ξ m) := by
  let i₀ : Fin (2 * k) := ⟨2 * m.1, by omega⟩
  let i₁ : Fin (2 * k) := ⟨2 * m.1 + 1, by omega⟩
  have hc0 : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦ ξ i₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff
  have hc1 : ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦ ξ i₁) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff
  exact ((contDiff_unitCircleVec.comp hc0).const_smul ((11 / 10 : ℝ) * ρ)).prodMk
    (contDiff_unitCircleVec.comp hc1)
/-- Uniform separation `(1 / 10) * ρ ≤ ‖((11 / 10) * ρ) • unitCircleVec θ - y‖` for `0 ≤ ρ` and
`‖y‖ ≤ ρ`. -/
theorem sub_norm_ge_tenth_of_norm_le {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ ρ) :
    (1 / 10 : ℝ) * ρ ≤ ‖((11 / 10 : ℝ) * ρ) • unitCircleVec θ - y‖ := by
  have hnorm : ‖((11 / 10 : ℝ) * ρ) • unitCircleVec θ‖ = (11 / 10 : ℝ) * ρ := by
    rw [norm_smul, norm_unitCircleVec, mul_one, Real.norm_of_nonneg (by positivity)]
  linarith [norm_sub_norm_le (((11 / 10 : ℝ) * ρ) • unitCircleVec θ) y]
/-- Strict exterior separation `(1 / 10) * ρ ≤ ‖((11 / 10) * ρ) • unitCircleVec θ - y‖` for `0 <
ρ` and every `y ∈ closure (planarDiskDomain ρ)`. -/
theorem sub_norm_ge_tenth_of_mem_closure_planarDiskDomain {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ closure (planarDiskDomain ρ)) :
    (1 / 10 : ℝ) * ρ ≤ ‖((11 / 10 : ℝ) * ρ) • unitCircleVec θ - y‖ :=
  sub_norm_ge_tenth_of_norm_le hρ.le θ ((mem_closure_planarDiskDomain_iff hρ).mp hy)
/-- Every point on the measurement circle of radius `1.1 * ρ` (`0 < ρ`) lies outside
`closure (planarDiskDomain ρ)`. -/
theorem measurementCircle_notMem_closure_planarDiskDomain {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ((11 / 10 : ℝ) * ρ) • unitCircleVec θ ∉ closure (planarDiskDomain ρ) := by
  rw [mem_closure_planarDiskDomain_iff hρ, norm_smul, norm_unitCircleVec, mul_one,
    Real.norm_of_nonneg (by positivity)]; linarith
/-- Every equiangular sensor position (`0 < ρ`) lies outside `closure (planarDiskDomain ρ)`. -/
theorem equiangularSensorPos_notMem_closure_planarDiskDomain (Ns : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin Ns) : equiangularSensorPos Ns ρ i ∉ closure (planarDiskDomain ρ) := by
  rw [equiangularSensorPos_def]; exact measurementCircle_notMem_closure_planarDiskDomain hρ _

/-- Stacked circular MRXI measurement matrix
$\mathbf{K}(\xi) \in \mathbb{R}^{(k N_s) \times N_c}$ for `k` angularly parametrized activations
and `Ns` equiangular inward-pointing sensors on the circle of radius `1.1 * ρ`. -/
def circularStackedMatrix {Nc k : ℕ} (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) : Matrix (Fin k × Fin Ns) (Fin Nc) ℝ :=
  mrxiStackedMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
    (angularDesignVec ρ ξ)
theorem circularStackedMatrix_def {Nc k : ℕ} (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (Ns : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularStackedMatrix ω ρ x Ns ξ =
      mrxiStackedMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
        (angularDesignVec ρ ξ) := rfl
@[simp, grind =] theorem circularStackedMatrix_apply {Nc k : ℕ} (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * k)))
    (m : Fin k) (i : Fin Ns) (j : Fin Nc) :
    circularStackedMatrix ω ρ x Ns ξ (m, i) j =
      mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
        (angularDesignVec ρ ξ m) i j := rfl
/-- Exact bridge identifying `circularStackedMatrix` with `ProbabilityTheory.stackedObsMatrix` of
the `k` single-activation circular system matrices. -/
theorem circularStackedMatrix_eq_stackedObsMatrix {Nc k : ℕ} (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularStackedMatrix ω ρ x Ns ξ =
      ProbabilityTheory.stackedObsMatrix (fun m ↦
        mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
          (angularDesignVec ρ ξ m)) := by
  ext ⟨m, i⟩ j; rw [circularStackedMatrix_apply, ProbabilityTheory.stackedObsMatrix_apply]

end CircularParametrization

/-! ### 2. Isotropic Noise, ROI Targets, Smoothness, Periodicity, Global Optima, and Orientation -/

section SmoothnessPeriodicityAndOrientation

/-- Isotropic Gaussian measurement noise covariance $\Gamma_{\mathrm{n}} = \eta^2 I$ with common
component standard deviation $\eta$. -/
def isotropicNoiseCov (n : Type*) [DecidableEq n] (η : ℝ) : Matrix n n ℝ := (η ^ 2) • 1
theorem isotropicNoiseCov_def (n : Type*) [DecidableEq n] (η : ℝ) :
    isotropicNoiseCov n η = (η ^ 2) • 1 := rfl
@[simp, grind =] theorem isotropicNoiseCov_apply (n : Type*) [DecidableEq n] (η : ℝ) (i j : n) :
    isotropicNoiseCov n η i j = if i = j then η ^ 2 else 0 := by
  simp [isotropicNoiseCov_def, Matrix.one_apply]
/-- Symmetry of `isotropicNoiseCov n η`. -/
theorem isSymm_isotropicNoiseCov (n : Type*) [DecidableEq n] (η : ℝ) :
    (isotropicNoiseCov n η).IsSymm := by ext i j; simp [eq_comm]
/-- Positive definiteness of `isotropicNoiseCov n η` whenever `0 < η`. -/
theorem posDef_isotropicNoiseCov (n : Type*) [DecidableEq n] {η : ℝ} (hη : 0 < η) :
    (isotropicNoiseCov n η).PosDef := by
  have heq : isotropicNoiseCov n η = Matrix.diagonal (fun _ : n ↦ η ^ 2) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [heq]; exact Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hη
/-- Stacking `k` independent isotropic stage noise covariances `isotropicNoiseCov n η` yields the
joint isotropic noise covariance `isotropicNoiseCov (Fin k × n) η`. -/
theorem blockDiagNoiseCov_isotropicNoiseCov {k : ℕ} (n : Type*) [DecidableEq n] (η : ℝ) :
    ProbabilityTheory.blockDiagNoiseCov (fun _ : Fin k ↦ isotropicNoiseCov n η) =
      isotropicNoiseCov (Fin k × n) η := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
  rw [ProbabilityTheory.blockDiagNoiseCov_apply, isotropicNoiseCov_apply, isotropicNoiseCov_apply]
  by_cases hm : m₁ = m₂ <;> simp [hm, Prod.mk.injEq]

/-- Diagonal region-of-interest matrix $I_{\mathrm{ROI}} \in \mathbb{R}^{N_c \times N_c}$ with $1$
on pixel indices in `R` and `0` outside `R`. -/
def roiDiagMatrix {Nc : ℕ} (R : Set (Fin Nc)) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.diagonal (R.indicator 1)
theorem roiDiagMatrix_def {Nc : ℕ} (R : Set (Fin Nc)) :
    roiDiagMatrix R = Matrix.diagonal (R.indicator 1) := rfl
@[simp, grind =] theorem roiDiagMatrix_apply {Nc : ℕ} (R : Set (Fin Nc)) (i j : Fin Nc) :
    roiDiagMatrix R i j = if i = j then R.indicator (1 : Fin Nc → ℝ) i else 0 := by
  rw [roiDiagMatrix_def, Matrix.diagonal_apply]
@[simp] theorem roiDiagMatrix_univ {Nc : ℕ} : roiDiagMatrix (Set.univ : Set (Fin Nc)) = 1 := by
  simp [roiDiagMatrix_def]
@[simp] theorem roiDiagMatrix_empty {Nc : ℕ} : roiDiagMatrix (∅ : Set (Fin Nc)) = 0 := by
  simp [roiDiagMatrix_def]
/-- Diagonal entry formula `roiDiagMatrix R j j = if j ∈ R then 1 else 0`. -/
theorem roiDiagMatrix_diag {Nc : ℕ} (R : Set (Fin Nc)) (j : Fin Nc) [Decidable (j ∈ R)] :
    roiDiagMatrix R j j = if j ∈ R then 1 else 0 := by simp [Set.indicator_apply]
/-- Symmetry of `roiDiagMatrix R`. -/
theorem isSymm_roiDiagMatrix {Nc : ℕ} (R : Set (Fin Nc)) : (roiDiagMatrix R).IsSymm :=
  Matrix.diagonal_transpose _
@[simp] theorem roiDiagMatrix_mul_self {Nc : ℕ} (R : Set (Fin Nc)) :
    roiDiagMatrix R * roiDiagMatrix R = roiDiagMatrix R := by
  rw [roiDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext j; by_cases hj : j ∈ R <;> simp [hj]
/-- `bayesAOptCriterion (roiDiagMatrix R) P` sums the posterior variances `P j j` over `j ∈ R`. -/
theorem bayesAOptCriterion_roiDiagMatrix {Nc : ℕ} (R : Set (Fin Nc))
    (P : Matrix (Fin Nc) (Fin Nc) ℝ) :
    ProbabilityTheory.bayesAOptCriterion (roiDiagMatrix R) P =
      ∑ j : Fin Nc, R.indicator (fun i ↦ P i i) j := by
  rw [ProbabilityTheory.bayesAOptCriterion_def, (isSymm_roiDiagMatrix R).eq, roiDiagMatrix_def,
    Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : j ∈ R <;> simp [hj]

/-- Expected $L^2$ reconstruction error estimate over an ROI $R \subseteq \{1, \dots, N_c\}$ on a
two-dimensional domain $\Omega$. -/
def expectedL2ROIError (Ω : Set (EuclideanSpace ℝ (Fin 2))) {Nc : ℕ} (R : Set (Fin Nc))
    (P : Matrix (Fin Nc) (Fin Nc) ℝ) : ℝ :=
  Real.sqrt (volume.real Ω / (Nc : ℝ) * ProbabilityTheory.bayesAOptCriterion (roiDiagMatrix R) P)
theorem expectedL2ROIError_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {Nc : ℕ} (R : Set (Fin Nc))
    (P : Matrix (Fin Nc) (Fin Nc) ℝ) :
    expectedL2ROIError Ω R P =
      Real.sqrt
        (volume.real Ω / (Nc : ℝ) * ProbabilityTheory.bayesAOptCriterion (roiDiagMatrix R) P) :=
  rfl
/-- Explicit circular-disk evaluation of `expectedL2ROIError` on `planarDiskDomain ρ` (`0 ≤ ρ`).
-/
theorem expectedL2ROIError_planarDiskDomain {ρ : ℝ} (hρ : 0 ≤ ρ) {Nc : ℕ} (R : Set (Fin Nc))
    (P : Matrix (Fin Nc) (Fin Nc) ℝ) :
    expectedL2ROIError (planarDiskDomain ρ) R P =
      Real.sqrt (Real.pi * ρ ^ 2 / (Nc : ℝ) *
        ProbabilityTheory.bayesAOptCriterion (roiDiagMatrix R) P) := by
  rw [expectedL2ROIError_def, volume_real_planarDiskDomain hρ]
/-- Guarded squaring identity `(expectedL2ROIError (planarDiskDomain ρ) R P) ^ 2 =
(π ρ² / Nc) * bayesAOptCriterion (roiDiagMatrix R) P` when `0 ≤ ρ` and `P.PosSemidef`. -/
theorem sq_expectedL2ROIError_planarDiskDomain {ρ : ℝ} (hρ : 0 ≤ ρ) {Nc : ℕ} (R : Set (Fin Nc))
    {P : Matrix (Fin Nc) (Fin Nc) ℝ} (hP : P.PosSemidef) :
    expectedL2ROIError (planarDiskDomain ρ) R P ^ 2 =
      Real.pi * ρ ^ 2 / (Nc : ℝ) * ProbabilityTheory.bayesAOptCriterion (roiDiagMatrix R) P := by
  rw [expectedL2ROIError_planarDiskDomain hρ, Real.sq_sqrt]
  exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg Nc))
    (ProbabilityTheory.bayesAOptCriterion_nonneg (roiDiagMatrix R) hP)

/-- Left-half semidiscoidal region of interest $\{j \mid (x_j)_0 < 0\}$ selecting pixels in the
open left half-plane. -/
def leftHalfDiskROI {Nc : ℕ} (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) : Set (Fin Nc) :=
  {j | x j 0 < 0}
theorem leftHalfDiskROI_def {Nc : ℕ} (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) :
    leftHalfDiskROI x = {j | x j 0 < 0} := rfl
@[simp, grind =] theorem mem_leftHalfDiskROI_iff {Nc : ℕ}
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} {j : Fin Nc} :
    j ∈ leftHalfDiskROI x ↔ x j 0 < 0 := Iff.rfl

/-- Posterior covariance matrix $\Sigma(\xi) \in \mathbb{R}^{N_c \times N_c}$ of the circular
multi-activation MRXI model with prior covariance `Γ₀` and isotropic noise standard deviation
`η`. -/
def circularPostCov {Nc k : ℕ} (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  ProbabilityTheory.bayesLinearPostCov Γ₀ (circularStackedMatrix ω ρ x Ns ξ)
    (isotropicNoiseCov (Fin k × Fin Ns) η)
theorem circularPostCov_def {Nc k : ℕ} (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularPostCov Γ₀ ω ρ x Ns η ξ =
      ProbabilityTheory.bayesLinearPostCov Γ₀ (circularStackedMatrix ω ρ x Ns ξ)
        (isotropicNoiseCov (Fin k × Fin Ns) η) := rfl
@[simp, grind =] theorem circularPostCov_apply {Nc k : ℕ} (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (i j : Fin Nc) :
    circularPostCov Γ₀ ω ρ x Ns η ξ i j =
      ProbabilityTheory.bayesLinearPostCov Γ₀ (circularStackedMatrix ω ρ x Ns ξ)
        (isotropicNoiseCov (Fin k × Fin Ns) η) i j := rfl
/-- Positive definiteness of `circularPostCov Γ₀ ω ρ x Ns η ξ` when `Γ₀.PosDef` and `0 < η`. -/
theorem posDef_circularPostCov {Nc k : ℕ} {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) {η : ℝ} (hη : 0 < η)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    (circularPostCov Γ₀ ω ρ x Ns η ξ).PosDef := by
  rw [circularPostCov_def]
  exact ProbabilityTheory.posDef_bayesLinearPostCov _ hΓ₀
    (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)

/-- Equivalence between `k`-step sequential assimilation (`seqBayesLinearPostCov`) and the batch
circular posterior covariance `circularPostCov` for `Γ₀.PosDef` and `0 < η`. -/
theorem seqBayesLinearPostCov_eq_circularPostCov {Nc k : ℕ} {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hΓ₀ : Γ₀.PosDef) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) {η : ℝ}
    (hη : 0 < η) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ProbabilityTheory.seqBayesLinearPostCov Γ₀
        (fun m ↦ mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
          (angularDesignVec ρ ξ m))
        (fun _ ↦ isotropicNoiseCov (Fin Ns) η) =
      circularPostCov Γ₀ ω ρ x Ns η ξ := by
  rw [ProbabilityTheory.seqBayesLinearPostCov_eq_stacked _ hΓ₀
      (fun _ ↦ posDef_isotropicNoiseCov (Fin Ns) hη),
    ← circularStackedMatrix_eq_stackedObsMatrix, blockDiagNoiseCov_isotropicNoiseCov,
    ← circularPostCov_def]

/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `ξ ↦ circularStackedMatrix
ω ρ x Ns ξ` on the unconstrained design space `EuclideanSpace ℝ (Fin (2 * k))` whenever `0 < ρ`
and `∀ j, ‖x j‖ ≤ ρ`. -/
theorem contDiff_circularStackedMatrix {Nc k : ℕ} (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ) :
    ContDiff ℝ ⊤ (circularStackedMatrix (k := k) ω ρ x Ns) := by
  have hsingle : ∀ m : Fin k, ContDiff ℝ ⊤
      (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦
        mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
          (angularDesignVec ρ ξ m)) := fun m ↦ by
    rw [contDiff_iff_contDiffAt]; intro ξ
    have hsep : ∀ j : Fin Nc, (angularDesignVec ρ ξ m).1 ≠ x j := fun j h_eq ↦ by
      have hge := sub_norm_ge_tenth_of_norm_le hρ.le (ξ ⟨2 * m.1, by omega⟩) (hx j)
      change (1 / 10 : ℝ) * ρ ≤ ‖(angularDesignVec ρ ξ m).1 - x j‖ at hge
      rw [h_eq, sub_self, norm_zero] at hge; linarith
    have hsm : ContDiffAt ℝ ⊤
        (fun q ↦ mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns) q)
        (angularDesignVec ρ ξ m) :=
      contDiffAt_mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns) hsep
    exact ContDiffAt.comp ξ
      (g := fun q ↦ mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns) q)
      (f := fun ζ ↦ angularDesignVec ρ ζ m) hsm (contDiff_angularDesignVec_apply ρ m).contDiffAt
  exact contDiff_pi.mpr fun ⟨m, i⟩ ↦ contDiff_pi.mpr fun j ↦
    (contDiff_pi.mp ((contDiff_pi.mp (hsingle m)) i)) j

section SmoothnessAndOptima
variable {Nc k : ℕ}

/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `ξ ↦ circularPostCov Γ₀ ω ρ
x Ns η ξ` for `Γ₀.PosDef`, `0 < ρ`, `0 < η`, and `∀ j, ‖x j‖ ≤ ρ`. -/
theorem contDiff_circularPostCov {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ)
    {η : ℝ} (hη : 0 < η) : ContDiff ℝ ⊤ (circularPostCov (k := k) Γ₀ ω ρ x Ns η) := by
  rw [funext (circularPostCov_def Γ₀ ω ρ x Ns η)]
  exact ProbabilityTheory.contDiff_bayesLinearPostCov
    (contDiff_circularStackedMatrix ω hρ hx Ns) hΓ₀ (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)
/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `ξ ↦ bayesAOptCriterion A
(circularPostCov Γ₀ ω ρ x Ns η ξ)`. -/
theorem contDiff_bayesAOptCriterion_circularPostCov {nw : Type*} [Fintype nw]
    (A : Matrix nw (Fin Nc) ℝ) {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦
      ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ)) := by
  simp only [circularPostCov_def]
  exact ProbabilityTheory.contDiff_bayesAOptCriterion_bayesLinearPostCov A
    (contDiff_circularStackedMatrix ω hρ hx Ns) hΓ₀ (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)
/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `ξ ↦ bayesDOptCriterion
(circularPostCov Γ₀ ω ρ x Ns η ξ)`. -/
theorem contDiff_bayesDOptCriterion_circularPostCov {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hΓ₀ : Γ₀.PosDef) (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ)) := by
  simp only [circularPostCov_def]
  exact ProbabilityTheory.contDiff_bayesDOptCriterion_bayesLinearPostCov
    (contDiff_circularStackedMatrix ω hρ hx Ns) hΓ₀ (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)
/-- Global real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) smoothness of `ξ ↦ bayesExpectedInfoGain
Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ)`. -/
theorem contDiff_bayesExpectedInfoGain_circularPostCov {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hΓ₀ : Γ₀.PosDef) (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦
      ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ)) := by
  simp only [circularPostCov_def]
  exact ProbabilityTheory.contDiff_bayesExpectedInfoGain_bayesLinearPostCov
    (contDiff_circularStackedMatrix ω hρ hx Ns) hΓ₀ (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)

/-- Invariance of `angularDesignVec ρ` under integer-multiple `2π` coordinate shifts. -/
theorem angularDesignVec_congr_add_int_mul_two_pi (ρ : ℝ)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (2 * k))}
    (h : ∀ l : Fin (2 * k), ∃ n : ℤ, ξ₁ l = ξ₂ l + (n : ℝ) * (2 * Real.pi)) :
    angularDesignVec ρ ξ₁ = angularDesignVec ρ ξ₂ := by
  ext m i
  · obtain ⟨n₀, hn₀⟩ := h ⟨2 * m.1, by omega⟩
    simp [angularDesignVec_apply, hn₀, unitCircleVec_add_int_mul_two_pi]
  · obtain ⟨n₁, hn₁⟩ := h ⟨2 * m.1 + 1, by omega⟩
    simp [angularDesignVec_apply, hn₁, unitCircleVec_add_int_mul_two_pi]
@[simp] theorem angularDesignVec_add_two_pi_single (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (l : Fin (2 * k)) :
    angularDesignVec ρ (ξ + (2 * Real.pi) • EuclideanSpace.single l 1) = angularDesignVec ρ ξ := by
  refine angularDesignVec_congr_add_int_mul_two_pi ρ fun r ↦ ?_
  by_cases hrl : r = l
  · subst hrl; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [hrl]⟩
@[simp] theorem circularStackedMatrix_add_two_pi_single (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (l : Fin (2 * k)) :
    circularStackedMatrix ω ρ x Ns (ξ + (2 * Real.pi) • EuclideanSpace.single l 1) =
      circularStackedMatrix ω ρ x Ns ξ := by simp [circularStackedMatrix_def]
@[simp] theorem circularPostCov_add_two_pi_single (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (l : Fin (2 * k)) :
    circularPostCov Γ₀ ω ρ x Ns η (ξ + (2 * Real.pi) • EuclideanSpace.single l 1) =
      circularPostCov Γ₀ ω ρ x Ns η ξ := by simp [circularPostCov_def]
/-- Coordinatewise `2π`-periodicity of the circular $A$-optimality objective. -/
theorem bayesAOptCriterion_circularPostCov_add_two_pi_single {nw : Type*} [Fintype nw]
    (A : Matrix nw (Fin Nc) ℝ) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (l : Fin (2 * k)) :
    ProbabilityTheory.bayesAOptCriterion A
        (circularPostCov Γ₀ ω ρ x Ns η (ξ + (2 * Real.pi) • EuclideanSpace.single l 1)) =
      ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_add_two_pi_single]
/-- Coordinatewise `2π`-periodicity of the circular $D$-optimality objective. -/
theorem bayesDOptCriterion_circularPostCov_add_two_pi_single
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (Ns : ℕ) (η : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) (l : Fin (2 * k)) :
    ProbabilityTheory.bayesDOptCriterion
        (circularPostCov Γ₀ ω ρ x Ns η (ξ + (2 * Real.pi) • EuclideanSpace.single l 1)) =
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_add_two_pi_single]

end SmoothnessAndOptima

/-- Compact fundamental hypercube $[0, 2\pi]^{2k} \subset \mathbb{R}^{2k}$. -/
def periodicDesignCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * k))) :=
  {ξ | ∀ l : Fin (2 * k), ξ l ∈ Set.Icc 0 (2 * Real.pi)}
theorem periodicDesignCube_def (k : ℕ) :
    periodicDesignCube k = {ξ | ∀ l : Fin (2 * k), ξ l ∈ Set.Icc 0 (2 * Real.pi)} := rfl
@[simp, grind =] theorem mem_periodicDesignCube_iff {k : ℕ}
    {ξ : EuclideanSpace ℝ (Fin (2 * k))} :
    ξ ∈ periodicDesignCube k ↔ ∀ l : Fin (2 * k), ξ l ∈ Set.Icc 0 (2 * Real.pi) := Iff.rfl
/-- Compactness of `periodicDesignCube k`. -/
theorem isCompact_periodicDesignCube (k : ℕ) : IsCompact (periodicDesignCube k) := by
  let e : (Fin (2 * k) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * k)) :=
    (EuclideanSpace.equiv (Fin (2 * k)) ℝ).symm
  have himg : periodicDesignCube k =
      e '' (Set.univ.pi fun _ : Fin (2 * k) ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext ξ; constructor
    · exact fun hξ ↦ ⟨e.symm ξ, fun l _ ↦ hξ l, e.apply_symm_apply ξ⟩
    · rintro ⟨v, hv, rfl⟩ l; exact hv l (Set.mem_univ l)
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

private def wrapToPeriodicCube {k : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  WithLp.toLp 2 fun l ↦ Int.fract (ξ l / (2 * Real.pi)) * (2 * Real.pi)
private lemma wrapToPeriodicCube_mem {k : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    wrapToPeriodicCube ξ ∈ periodicDesignCube k := fun l ↦
  ⟨mul_nonneg (Int.fract_nonneg _) (by positivity),
    calc Int.fract (ξ l / (2 * Real.pi)) * (2 * Real.pi)
        ≤ 1 * (2 * Real.pi) := mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (by positivity)
      _ = 2 * Real.pi := one_mul _⟩
private lemma angularDesignVec_wrapToPeriodicCube {k : ℕ} (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    angularDesignVec ρ (wrapToPeriodicCube ξ) = angularDesignVec ρ ξ := by
  refine angularDesignVec_congr_add_int_mul_two_pi ρ fun l ↦ ⟨-⌊ξ l / (2 * Real.pi)⌋, ?_⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hfr : Int.fract (ξ l / (2 * Real.pi)) + (⌊ξ l / (2 * Real.pi)⌋ : ℝ) =
      ξ l / (2 * Real.pi) := Int.fract_add_floor _
  have hmul : (Int.fract (ξ l / (2 * Real.pi)) + (⌊ξ l / (2 * Real.pi)⌋ : ℝ)) * (2 * Real.pi) =
      ξ l := by rw [hfr, div_mul_cancel₀ _ hpi]
  change Int.fract (ξ l / (2 * Real.pi)) * (2 * Real.pi) = _; push_cast; linarith
private lemma exists_isMinOn_univ_and_bddBelow_of_wrap {k : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin (2 * k)) → ℝ} (hcont : Continuous Ψ)
    (hwrap : ∀ ξ, Ψ (wrapToPeriodicCube ξ) = Ψ ξ) :
    (∃ ξ_opt ∈ periodicDesignCube k, IsMinOn Ψ Set.univ ξ_opt) ∧ BddBelow (Set.range Ψ) := by
  have hne : (periodicDesignCube k).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, by positivity⟩⟩
  obtain ⟨ξ_opt, hmem, hmin_cube⟩ :=
    (isCompact_periodicDesignCube k).exists_isMinOn hne hcont.continuousOn
  have hmin_univ : IsMinOn Ψ Set.univ ξ_opt := fun ξ _ ↦ by
    change Ψ ξ_opt ≤ Ψ ξ; rw [← hwrap ξ]; exact hmin_cube (wrapToPeriodicCube_mem ξ)
  exact ⟨⟨ξ_opt, hmem, hmin_univ⟩, ⟨Ψ ξ_opt, by rintro _ ⟨ξ, rfl⟩; exact hmin_univ (mem_univ ξ)⟩⟩

/-- Global lower-boundedness of the unconstrained circular $A$-optimality objective. -/
theorem bddBelow_range_bayesAOptCriterion_circularPostCov {nw : Type*} [Fintype nw] {Nc k : ℕ}
    (A : Matrix nw (Fin Nc) ℝ) {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ)
    {η : ℝ} (hη : 0 < η) :
    BddBelow (Set.range fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦
      ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ)) := by
  refine (exists_isMinOn_univ_and_bddBelow_of_wrap
    (contDiff_bayesAOptCriterion_circularPostCov A hΓ₀ ω hρ hx Ns hη).continuous fun ξ ↦ ?_).2
  simp [circularPostCov_def, circularStackedMatrix_def, angularDesignVec_wrapToPeriodicCube]
/-- Global minimizer attainment on `Set.univ` (attained inside `[0, 2π]^{2k}`) for the circular
$A$-optimality objective. -/
theorem exists_isMinOn_bayesAOptCriterion_circularPostCov {nw : Type*} [Fintype nw] {Nc k : ℕ}
    (A : Matrix nw (Fin Nc) ℝ) {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ ξ_opt : EuclideanSpace ℝ (Fin (2 * k)), ξ_opt ∈ periodicDesignCube k ∧
      IsMinOn (fun ξ ↦ ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ))
        Set.univ ξ_opt := by
  obtain ⟨⟨ξ_opt, hmem, hmin⟩, -⟩ := exists_isMinOn_univ_and_bddBelow_of_wrap
    (Ψ := fun ξ ↦ ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ))
    (contDiff_bayesAOptCriterion_circularPostCov A hΓ₀ ω hρ hx Ns hη).continuous
    (fun ξ ↦ by
      simp [circularPostCov_def, circularStackedMatrix_def, angularDesignVec_wrapToPeriodicCube])
  exact ⟨ξ_opt, hmem, hmin⟩
/-- Global lower-boundedness of the unconstrained circular $D$-optimality objective. -/
theorem bddBelow_range_bayesDOptCriterion_circularPostCov {Nc k : ℕ}
    {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ) {η : ℝ} (hη : 0 < η) :
    BddBelow (Set.range fun ξ : EuclideanSpace ℝ (Fin (2 * k)) ↦
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ)) := by
  refine (exists_isMinOn_univ_and_bddBelow_of_wrap
    (contDiff_bayesDOptCriterion_circularPostCov hΓ₀ ω hρ hx Ns hη).continuous fun ξ ↦ ?_).2
  simp [circularPostCov_def, circularStackedMatrix_def, angularDesignVec_wrapToPeriodicCube]
/-- Global minimizer attainment on `Set.univ` (attained inside `[0, 2π]^{2k}`) for the circular
$D$-optimality objective. -/
theorem exists_isMinOn_bayesDOptCriterion_circularPostCov {Nc k : ℕ}
    {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ξ_opt : EuclideanSpace ℝ (Fin (2 * k)), ξ_opt ∈ periodicDesignCube k ∧
      IsMinOn (fun ξ ↦ ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ))
        Set.univ ξ_opt := by
  obtain ⟨⟨ξ_opt, hmem, hmin⟩, -⟩ := exists_isMinOn_univ_and_bddBelow_of_wrap
    (Ψ := fun ξ ↦ ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ))
    (contDiff_bayesDOptCriterion_circularPostCov hΓ₀ ω hρ hx Ns hη).continuous
    (fun ξ ↦ by
      simp [circularPostCov_def, circularStackedMatrix_def, angularDesignVec_wrapToPeriodicCube])
  exact ⟨ξ_opt, hmem, hmin⟩

/-- Shifting `angularOrientIdx m` by `π` reverses the `m`-th dipole moment while preserving its
position and all other activations `r ≠ m`. -/
theorem angularDesignVec_orient_add_pi {k : ℕ} (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (m r : Fin k) :
    angularDesignVec ρ (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1) r =
      if r = m then ((angularDesignVec ρ ξ m).1, -(angularDesignVec ρ ξ m).2)
      else angularDesignVec ρ ξ r := by
  let ξ' : EuclideanSpace ℝ (Fin (2 * k)) :=
    ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1
  have hp : ξ' (angularPosIdx r) = ξ (angularPosIdx r) := by
    simp [ξ', angularPosIdx_ne_angularOrientIdx r m]
  by_cases hrm : r = m
  · subst hrm
    have ho : ξ' (angularOrientIdx r) = ξ (angularOrientIdx r) + Real.pi := by simp [ξ']
    change angularActivation ρ (ξ' (angularPosIdx r)) (ξ' (angularOrientIdx r)) = _
    rw [hp, ho]; simp [angularActivation_def, angularPosIdx, angularOrientIdx]
  · have hne : angularOrientIdx r ≠ angularOrientIdx m := fun h ↦
      hrm (Fin.ext (by have hv := congrArg Fin.val h; dsimp [angularOrientIdx] at hv; omega))
    have ho : ξ' (angularOrientIdx r) = ξ (angularOrientIdx r) := by simp [ξ', hne]
    change angularActivation ρ (ξ' (angularPosIdx r)) (ξ' (angularOrientIdx r)) = _
    rw [hp, ho]; simp [hrm, angularPosIdx, angularOrientIdx]
/-- Shifting `angularOrientIdx m` by `π` negates row block `m` of `circularStackedMatrix` and
leaves all other row blocks unchanged. -/
theorem circularStackedMatrix_orient_add_pi {Nc k : ℕ} (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (m r : Fin k) (i : Fin Ns) (j : Fin Nc) :
    circularStackedMatrix ω ρ x Ns
        (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1) (r, i) j =
      (if r = m then -1 else 1) * circularStackedMatrix ω ρ x Ns ξ (r, i) j := by
  rw [circularStackedMatrix_apply, angularDesignVec_orient_add_pi]
  by_cases hrm : r = m
  · subst hrm; simp
  · simp [hrm]
/-- Shifting `angularOrientIdx m` by `π` negates the noiseless measurements of activation `m` and
preserves all other activations. -/
theorem mrxiStackedMeas_orient_add_pi {Nc k : ℕ} (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (c : Fin Nc → ℝ) (m r : Fin k) (i : Fin Ns) :
    mrxiStackedMeas ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
        (angularDesignVec ρ (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1))
        c (r, i) =
      (if r = m then -1 else 1) *
        mrxiStackedMeas ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
          (angularDesignVec ρ ξ) c (r, i) := by
  simp only [mrxiStackedMeas_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry := circularStackedMatrix_orient_add_pi ω ρ x Ns ξ m r i j
  simp only [circularStackedMatrix_def] at hentry; rw [hentry, mul_assoc]
@[simp] theorem circularPostCov_orient_add_pi {Nc k : ℕ} (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (m : Fin k) :
    circularPostCov Γ₀ ω ρ x Ns η
        (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1) =
      circularPostCov Γ₀ ω ρ x Ns η ξ := by
  let s : Fin k → ℝ := fun r ↦ if r = m then -1 else 1
  have hs : ∀ r : Fin k, (s r) ^ 2 = 1 := fun r ↦ by dsimp [s]; split_ifs <;> norm_num
  have hK : circularStackedMatrix ω ρ x Ns
        (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1) =
      ProbabilityTheory.stackedObsMatrix (fun r ↦ s r •
        mrxiSingleMatrix ω x (equiangularSensorPos Ns ρ) (equiangularSensorDir Ns)
          (angularDesignVec ρ ξ r)) := by
    ext ⟨r, i⟩ j
    rw [circularStackedMatrix_orient_add_pi, ProbabilityTheory.stackedObsMatrix_apply,
      Matrix.smul_apply, smul_eq_mul, circularStackedMatrix_apply]
  rw [circularPostCov_def, circularPostCov_def, hK, circularStackedMatrix_eq_stackedObsMatrix,
    ← blockDiagNoiseCov_isotropicNoiseCov]
  exact ProbabilityTheory.bayesLinearPostCov_stackedObsMatrix_smul Γ₀ _ _ hs
/-- Orientation-reversal invariance of the circular $A$-optimality target. -/
theorem bayesAOptCriterion_circularPostCov_orient_add_pi {nw : Type*} [Fintype nw] {Nc k : ℕ}
    (A : Matrix nw (Fin Nc) ℝ) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) (m : Fin k) :
    ProbabilityTheory.bayesAOptCriterion A
        (circularPostCov Γ₀ ω ρ x Ns η
          (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1)) =
      ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_orient_add_pi]
/-- Orientation-reversal invariance of the circular $D$-optimality target. -/
theorem bayesDOptCriterion_circularPostCov_orient_add_pi {Nc k : ℕ}
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (Ns : ℕ) (η : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) (m : Fin k) :
    ProbabilityTheory.bayesDOptCriterion
        (circularPostCov Γ₀ ω ρ x Ns η
          (ξ + Real.pi • EuclideanSpace.single (angularOrientIdx m) 1)) =
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_orient_add_pi]

/-- Visualization post-processing operator reversing dipole activations `(a, α)` that point toward
the interior of the measurement circle (`⟪a, α⟫_ℝ < 0`). -/
def orientOutward (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  if ⟪p.1, p.2⟫_ℝ < 0 then (p.1, -p.2) else p
theorem orientOutward_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    orientOutward p = if ⟪p.1, p.2⟫_ℝ < 0 then (p.1, -p.2) else p := rfl
@[simp] theorem orientOutward_fst (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (orientOutward p).1 = p.1 := by rw [orientOutward_def]; split_ifs <;> rfl
@[simp] theorem norm_orientOutward_snd (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ‖(orientOutward p).2‖ = ‖p.2‖ := by rw [orientOutward_def]; split_ifs <;> simp
/-- After `orientOutward`, the dipole moment has nonnegative radial inner product
(`0 ≤ ⟪a, α'⟫_ℝ`). -/
theorem inner_orientOutward_nonneg (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪(orientOutward p).1, (orientOutward p).2⟫_ℝ := by
  rw [orientOutward_def]; split_ifs with h
  · simp only [inner_neg_right]; linarith
  · linarith
@[simp] theorem orientOutward_idem (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    orientOutward (orientOutward p) = orientOutward p := by
  have h := inner_orientOutward_nonneg p
  rw [orientOutward_def, ite_eq_right_iff]; intro hlt; linarith
/-- `orientOutward` fixes every activation of `equidistantOutwardVec k` when `0 ≤ ρ`. -/
theorem orientOutward_equidistantOutwardVec {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (m : Fin k) :
    orientOutward (angularDesignVec ρ (equidistantOutwardVec k) m) =
      angularDesignVec ρ (equidistantOutwardVec k) m := by
  rw [orientOutward_def, angularDesignVec_equidistantOutwardVec, ite_eq_right_iff]; intro hlt
  simp only [angularActivation_fst, angularActivation_snd] at hlt
  have hnonneg : 0 ≤ ⟪((11 / 10 : ℝ) * ρ) • unitCircleVec (2 * Real.pi * (m : ℝ) / k),
      unitCircleVec (2 * Real.pi * (m : ℝ) / k)⟫_ℝ := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_unitCircleVec]
    simp only [RCLike.conj_to_real, one_pow, mul_one]; positivity
  linarith
@[simp] theorem bayesLinearPostCov_mrxiSingleMatrix_orientOutward {Nc Ns : ℕ}
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (Γₙ : Matrix (Fin Ns) (Fin Ns) ℝ) :
    ProbabilityTheory.bayesLinearPostCov Γ₀ (mrxiSingleMatrix ω x s σ (orientOutward p)) Γₙ =
      ProbabilityTheory.bayesLinearPostCov Γ₀ (mrxiSingleMatrix ω x s σ p) Γₙ := by
  rw [orientOutward_def]; split_ifs
  · rw [mrxiSingleMatrix_neg_right, ProbabilityTheory.bayesLinearPostCov_neg]
  · rfl
/-- Multi-activation stacked posterior covariance invariance under componentwise `orientOutward`
for any block-diagonal stage noise covariance `blockDiagNoiseCov Γₙ`. -/
theorem bayesLinearPostCov_mrxiStackedMatrix_orientOutward_blockDiag {Nc Ns k : ℕ}
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (p : Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (Γₙ : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ) :
    ProbabilityTheory.bayesLinearPostCov Γ₀
        (mrxiStackedMatrix ω x s σ (fun m ↦ orientOutward (p m)))
        (ProbabilityTheory.blockDiagNoiseCov Γₙ) =
      ProbabilityTheory.bayesLinearPostCov Γ₀ (mrxiStackedMatrix ω x s σ p)
        (ProbabilityTheory.blockDiagNoiseCov Γₙ) := by
  let sgn : Fin k → ℝ := fun m ↦ if ⟪(p m).1, (p m).2⟫_ℝ < 0 then -1 else 1
  have hsgn : ∀ m : Fin k, (sgn m) ^ 2 = 1 := fun m ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hstack_out : mrxiStackedMatrix ω x s σ (fun m ↦ orientOutward (p m)) =
      ProbabilityTheory.stackedObsMatrix (fun m ↦ sgn m • mrxiSingleMatrix ω x s σ (p m)) := by
    ext ⟨m, i⟩ j
    rw [mrxiStackedMatrix_apply, ProbabilityTheory.stackedObsMatrix_apply, orientOutward_def]
    dsimp [sgn]; split_ifs <;> simp
  have hstack_in : mrxiStackedMatrix ω x s σ p =
      ProbabilityTheory.stackedObsMatrix (fun m ↦ mrxiSingleMatrix ω x s σ (p m)) := by
    ext ⟨m, i⟩ j; rw [mrxiStackedMatrix_apply, ProbabilityTheory.stackedObsMatrix_apply]
  rw [hstack_out, hstack_in]
  exact ProbabilityTheory.bayesLinearPostCov_stackedObsMatrix_smul Γ₀ _ Γₙ hsgn
@[simp] theorem bayesLinearPostCov_mrxiStackedMatrix_orientOutward {Nc Ns k : ℕ}
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (p : Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    ProbabilityTheory.bayesLinearPostCov Γ₀
        (mrxiStackedMatrix ω x s σ (fun m ↦ orientOutward (p m)))
        (isotropicNoiseCov (Fin k × Fin Ns) η) =
      ProbabilityTheory.bayesLinearPostCov Γ₀ (mrxiStackedMatrix ω x s σ p)
        (isotropicNoiseCov (Fin k × Fin Ns) η) := by
  rw [← blockDiagNoiseCov_isotropicNoiseCov,
    bayesLinearPostCov_mrxiStackedMatrix_orientOutward_blockDiag]
/-- Multi-activation $A$-optimality invariance under componentwise `orientOutward`. -/
theorem bayesAOptCriterion_mrxiStackedMatrix_orientOutward {nw : Type*} [Fintype nw] {Nc Ns k : ℕ}
    (A : Matrix nw (Fin Nc) ℝ) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (p : Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    ProbabilityTheory.bayesAOptCriterion A
        (ProbabilityTheory.bayesLinearPostCov Γ₀
          (mrxiStackedMatrix ω x s σ (fun m ↦ orientOutward (p m)))
          (isotropicNoiseCov (Fin k × Fin Ns) η)) =
      ProbabilityTheory.bayesAOptCriterion A
        (ProbabilityTheory.bayesLinearPostCov Γ₀ (mrxiStackedMatrix ω x s σ p)
          (isotropicNoiseCov (Fin k × Fin Ns) η)) := by
  rw [bayesLinearPostCov_mrxiStackedMatrix_orientOutward]
/-- Multi-activation $D$-optimality invariance under componentwise `orientOutward`. -/
theorem bayesDOptCriterion_mrxiStackedMatrix_orientOutward {Nc Ns k : ℕ}
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    (p : Fin k → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    ProbabilityTheory.bayesDOptCriterion
        (ProbabilityTheory.bayesLinearPostCov Γ₀
          (mrxiStackedMatrix ω x s σ (fun m ↦ orientOutward (p m)))
          (isotropicNoiseCov (Fin k × Fin Ns) η)) =
      ProbabilityTheory.bayesDOptCriterion
        (ProbabilityTheory.bayesLinearPostCov Γ₀ (mrxiStackedMatrix ω x s σ p)
          (isotropicNoiseCov (Fin k × Fin Ns) η)) := by
  rw [bayesLinearPostCov_mrxiStackedMatrix_orientOutward]

end SmoothnessPeriodicityAndOrientation

/-! ### 3. Remark 6.1: Physical Amplitude Scaling and 2D Spatial Dilation Laws -/

section PhysicalScalingInvariances
variable {Nc k : ℕ}

/-- Rescaling `ω ↦ s * ω` scales `circularStackedMatrix` by `s`. -/
theorem circularStackedMatrix_mul_omega (s ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (Ns : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularStackedMatrix (s * ω) ρ x Ns ξ = s • circularStackedMatrix ω ρ x Ns ξ := by
  ext ⟨m, i⟩ j
  simp only [circularStackedMatrix_apply, mrxiSingleMatrix_apply, mrxiPixelVec_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc]
private lemma isotropicNoiseCov_mul_abs (n : Type*) [DecidableEq n] (s η : ℝ) :
    isotropicNoiseCov n (|s| * η) = (s ^ 2) • isotropicNoiseCov n η := by
  ext i j; simp only [isotropicNoiseCov_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, sq_abs]
  split_ifs <;> ring
private lemma isotropicNoiseCov_mul (n : Type*) [DecidableEq n] (s η : ℝ) :
    isotropicNoiseCov n (s * η) = (s ^ 2) • isotropicNoiseCov n η := by
  ext i j; simp only [isotropicNoiseCov_apply, Matrix.smul_apply, smul_eq_mul, mul_pow]
  split_ifs <;> ring
/-- Amplitude scaling invariance: for `s ≠ 0`, simultaneously scaling
`ω ↦ s * ω` and `η ↦ |s| * η` leaves `circularPostCov` identically unchanged. -/
theorem circularPostCov_mul_omega_abs_eta (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) {s : ℝ} (hs : s ≠ 0)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularPostCov Γ₀ (s * ω) ρ x Ns (|s| * η) ξ = circularPostCov Γ₀ ω ρ x Ns η ξ := by
  rw [circularPostCov_def, circularPostCov_def, circularStackedMatrix_mul_omega,
    isotropicNoiseCov_mul_abs]
  exact ProbabilityTheory.bayesLinearPostCov_smul_sq Γ₀ _ _ hs
/-- Amplitude scaling invariance of the circular $A$-optimality target for `s ≠ 0`. -/
theorem bayesAOptCriterion_circularPostCov_mul_omega_abs_eta {nw : Type*} [Fintype nw]
    (A : Matrix nw (Fin Nc) ℝ) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) {s : ℝ} (hs : s ≠ 0) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ (s * ω) ρ x Ns (|s| * η) ξ) =
      ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_mul_omega_abs_eta Γ₀ hs]
/-- Amplitude scaling invariance of the circular $D$-optimality target for `s ≠ 0`. -/
theorem bayesDOptCriterion_circularPostCov_mul_omega_abs_eta (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    {s : ℝ} (hs : s ≠ 0) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ (s * ω) ρ x Ns (|s| * η) ξ) =
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_mul_omega_abs_eta Γ₀ hs]
/-- Homogeneity of degree `-6` of `mrxiKernel` under simultaneous positive spatial dilation
`(a, w, y) ↦ (c • a, c • w, c • y)` (`0 < c`). -/
theorem mrxiKernel_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c)
    (σ a α w y : EuclideanSpace ℝ (Fin d)) :
    mrxiKernel σ (c • a) α (c • w) (c • y) = c⁻¹ ^ 6 * mrxiKernel σ a α w y := by
  rw [mrxiKernel_apply, mrxiKernel_apply, ← smul_sub c w y, ← smul_sub c y a,
    dipoleTensor_smul_pos hc, dipoleTensor_smul_pos hc]
  simp only [smul_apply, map_smul, inner_smul_right, smul_smul]; ring
/-- Two-dimensional spatial dilation law for `circularStackedMatrix`:
for `0 < c`, dilating `ρ ↦ c * ρ`, `x_j ↦ c • x_j`, and `ω ↦ c ^ 2 * ω` scales
`circularStackedMatrix` by `c ^ (-4 : ℤ)`. -/
theorem circularStackedMatrix_spatial_dilation {c : ℝ} (hc : 0 < c) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularStackedMatrix (c ^ 2 * ω) (c * ρ) (fun j ↦ c • x j) Ns ξ =
      (c ^ (-4 : ℤ)) • circularStackedMatrix ω ρ x Ns ξ := by
  ext ⟨m, i⟩ j
  have ha : ((11 / 10 : ℝ) * (c * ρ)) • unitCircleVec (ξ ⟨2 * m.1, by omega⟩) =
      c • (((11 / 10 : ℝ) * ρ) • unitCircleVec (ξ ⟨2 * m.1, by omega⟩)) := by
    rw [smul_smul]; congr 1; ring
  simp only [circularStackedMatrix_apply, mrxiSingleMatrix_apply, mrxiPixelVec_apply,
    angularDesignVec_apply, angularActivation_fst, angularActivation_snd,
    equiangularSensorPos_mul, ha, mrxiKernel_smul_pos hc, Matrix.smul_apply, smul_eq_mul]
  rw [zpow_neg, zpow_ofNat]; field_simp [hc.ne']
/-- Two-dimensional spatial dilation invariance of `circularPostCov`:
for `0 < c`, rescaling `(ω, ρ, x, η) ↦ (c ^ 2 * ω, c * ρ, c • x, c ^ (-4 : ℤ) * η)` leaves
`circularPostCov` identically unchanged. -/
theorem circularPostCov_spatial_dilation (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) {c : ℝ} (hc : 0 < c)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    circularPostCov Γ₀ (c ^ 2 * ω) (c * ρ) (fun j ↦ c • x j) Ns (c ^ (-4 : ℤ) * η) ξ =
      circularPostCov Γ₀ ω ρ x Ns η ξ := by
  rw [circularPostCov_def, circularPostCov_def, circularStackedMatrix_spatial_dilation hc,
    isotropicNoiseCov_mul]
  exact ProbabilityTheory.bayesLinearPostCov_smul_sq Γ₀ _ _ (zpow_ne_zero (-4) hc.ne')
/-- Spatial dilation invariance of the circular $A$-optimality target for `0 < c`. -/
theorem bayesAOptCriterion_circularPostCov_spatial_dilation {nw : Type*} [Fintype nw]
    (A : Matrix nw (Fin Nc) ℝ) (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) {c : ℝ} (hc : 0 < c) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ProbabilityTheory.bayesAOptCriterion A
        (circularPostCov Γ₀ (c ^ 2 * ω) (c * ρ) (fun j ↦ c • x j) Ns (c ^ (-4 : ℤ) * η) ξ) =
      ProbabilityTheory.bayesAOptCriterion A (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_spatial_dilation Γ₀ hc]
/-- Spatial dilation invariance of the circular $D$-optimality target for `0 < c`. -/
theorem bayesDOptCriterion_circularPostCov_spatial_dilation (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    {c : ℝ} (hc : 0 < c) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ProbabilityTheory.bayesDOptCriterion
        (circularPostCov Γ₀ (c ^ 2 * ω) (c * ρ) (fun j ↦ c • x j) Ns (c ^ (-4 : ℤ) * η) ξ) =
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_spatial_dilation Γ₀ hc]

end PhysicalScalingInvariances

/-! ### 4. Squared-Exponential / Gaussian RBF Prior Covariance -/

section GaussianRBFPrior

/-- Squared-exponential (Gaussian RBF) prior covariance matrix: $(\Gamma_0)_{i,j} = \gamma^2
\exp(-\|x_i - x_j\|^2 / (2\ell^2))$. -/
def gaussianRBFCov {d Nc : ℕ} (γ ℓ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.of fun i j ↦ γ ^ 2 * Real.exp (-‖x i - x j‖ ^ 2 / (2 * ℓ ^ 2))
theorem gaussianRBFCov_def {d Nc : ℕ} (γ ℓ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) :
    gaussianRBFCov γ ℓ x =
      Matrix.of fun i j ↦ γ ^ 2 * Real.exp (-‖x i - x j‖ ^ 2 / (2 * ℓ ^ 2)) := rfl
@[simp, grind =] theorem gaussianRBFCov_apply {d Nc : ℕ} (γ ℓ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin d)) (i j : Fin Nc) :
    gaussianRBFCov γ ℓ x i j = γ ^ 2 * Real.exp (-‖x i - x j‖ ^ 2 / (2 * ℓ ^ 2)) := rfl
/-- Symmetry of `gaussianRBFCov γ ℓ x`. -/
theorem isSymm_gaussianRBFCov {d Nc : ℕ} (γ ℓ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d)) :
    (gaussianRBFCov γ ℓ x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gaussianRBFCov_apply, norm_sub_rev]
/-- Diagonal variance formula `(gaussianRBFCov γ ℓ x) i i = γ ^ 2`. -/
theorem gaussianRBFCov_diag {d Nc : ℕ} (γ ℓ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin d))
    (i : Fin Nc) : gaussianRBFCov γ ℓ x i i = γ ^ 2 := by simp
/-- Scale invariance of `gaussianRBFCov` under simultaneous dilation of `ℓ` and `x` (`0 < c`). -/
theorem gaussianRBFCov_smul_pos {d Nc : ℕ} {c : ℝ} (hc : 0 < c) (γ ℓ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin d)) :
    gaussianRBFCov γ (c * ℓ) (fun j ↦ c • x j) = gaussianRBFCov γ ℓ x := by
  ext i j
  simp only [gaussianRBFCov_apply, ← smul_sub c (x i) (x j), norm_smul,
    Real.norm_of_nonneg hc.le]
  congr 2; by_cases hℓ : ℓ = 0
  · simp [hℓ]
  · field_simp [hc.ne', hℓ]
/-- **Strict positive definiteness of `gaussianRBFCov`**: for `0 < γ`,
`0 < ℓ`, and `Function.Injective x`, `gaussianRBFCov γ ℓ x` is strictly positive definite. -/
theorem posDef_gaussianRBFCov {d Nc : ℕ} {γ ℓ : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (gaussianRBFCov γ ℓ x).PosDef := by
  have hherm : (gaussianRBFCov γ ℓ x).IsHermitian := by
    ext i j; simp [gaussianRBFCov_apply, norm_sub_rev]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun c hc ↦ ?_
  cases Nc with
  | zero => exact absurd (Subsingleton.elim c 0) hc
  | succ N =>
    let t : ℝ := 1 / (2 * ℓ ^ 2)
    have ht : 0 < t := by positivity
    have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    rw [Matrix.isStrictlyCPD_iff] at hcpd
    have hann : ∀ p ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)),
        ∑ j : Fin (N + 1), c j * p (x j) = 0 := fun p hp ↦ by
      obtain rfl : p = 0 := by simpa using hp
      simp
    have hpos := hcpd.2 N x hx c hc hann
    have hquad : star c ⬝ᵥ (gaussianRBFCov γ ℓ x *ᵥ c) =
        γ ^ 2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          c i * c j * RadialBasis.gaussianKernel t (x i) (x j) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, gaussianRBFCov_apply,
        RadialBasis.gaussianKernel_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : -‖x i - x j‖ ^ 2 / (2 * ℓ ^ 2) = -t * ‖x i - x j‖ ^ 2 := by dsimp [t]; ring
      rw [hexp]; ring
    rw [hquad]; exact mul_pos (sq_pos_of_pos hγ) hpos
/-- Exact injectivity characterization of positive definiteness of `gaussianRBFCov γ ℓ x` for
`0 < γ` and `0 < ℓ`. -/
theorem posDef_gaussianRBFCov_iff {d Nc : ℕ} {γ ℓ : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin d)} :
    (gaussianRBFCov γ ℓ x).PosDef ↔ Function.Injective x := by
  refine ⟨fun hpd i₁ i₂ h_eq ↦ ?_, posDef_gaussianRBFCov hγ hℓ⟩
  by_contra hne
  let e₁ : Fin Nc → ℝ := Pi.single i₁ 1; let e₂ : Fin Nc → ℝ := Pi.single i₂ 1
  let c : Fin Nc → ℝ := e₁ - e₂
  have hc : c ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 i₁; simp [c, e₁, e₂, hne] at h1
  have hmv : gaussianRBFCov γ ℓ x *ᵥ c = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, c, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      Pi.zero_apply]
    have hs1 : ∑ j : Fin Nc, gaussianRBFCov γ ℓ x r j * e₁ j = gaussianRBFCov γ ℓ x r i₁ :=
      Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [e₁, hj])
        (fun hi ↦ absurd (Finset.mem_univ i₁) hi) |>.trans (by simp [e₁])
    have hs2 : ∑ j : Fin Nc, gaussianRBFCov γ ℓ x r j * e₂ j = gaussianRBFCov γ ℓ x r i₂ :=
      Finset.sum_eq_single i₂ (fun j _ hj ↦ by simp [e₂, hj])
        (fun hi ↦ absurd (Finset.mem_univ i₂) hi) |>.trans (by simp [e₂])
    rw [hs1, hs2, gaussianRBFCov_apply, gaussianRBFCov_apply, h_eq, sub_self]
  have hpos := hpd.dotProduct_mulVec_pos hc
  rw [hmv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

end GaussianRBFPrior

/-! ### 5. Scaled Information Gain and Source Erratum #2 Disproof (Section 6.1.1, line 521) -/

section ScaledInfoGainAndErratum
variable {Nc k : ℕ}

/-- Explicit representation of the scaled circular expected information gain
`2⁻¹ * (Real.log Γ₀.det - bayesDOptCriterion (circularPostCov ... ξ))`. -/
theorem bayesExpectedInfoGain_circularPostCov_eq (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ)
    (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ) =
      2⁻¹ * (Real.log Γ₀.det -
        ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ)) :=
  ProbabilityTheory.bayesExpectedInfoGain_def Γ₀ _
/-- Nonnegativity `0 ≤ bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ)` for
`Γ₀.PosDef` and `0 < η`. -/
theorem bayesExpectedInfoGain_circularPostCov_nonneg {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hΓ₀ : Γ₀.PosDef) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) {η : ℝ}
    (hη : 0 < η) (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    0 ≤ ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_def]
  exact ProbabilityTheory.bayesExpectedInfoGain_bayesLinearPostCov_nonneg _ hΓ₀
    (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)
/-- **Expected Kullback–Leibler divergence identity for circular MRXI**: for `Γ₀.PosDef`, `0 < η`,
and any prior mean `m₀`, the expected posterior-to-prior KL divergence under the marginal circular
measurement law equals `bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ)`. -/
theorem integral_klDiv_eq_bayesExpectedInfoGain_circularPostCov (m₀ : EuclideanSpace ℝ (Fin Nc))
    {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (hΓ₀ : Γ₀.PosDef) (ω ρ : ℝ)
    (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) {η : ℝ} (hη : 0 < η)
    (ξ : EuclideanSpace ℝ (Fin (2 * k))) :
    ∫ y, (InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian
          (ProbabilityTheory.bayesLinearPostMeanEuclid m₀ Γ₀
            (circularStackedMatrix ω ρ x Ns ξ) (isotropicNoiseCov (Fin k × Fin Ns) η) y)
          (circularPostCov Γ₀ ω ρ x Ns η ξ))
        (ProbabilityTheory.multivariateGaussian m₀ Γ₀)).toReal
      ∂(ProbabilityTheory.multivariateGaussian
        ((circularStackedMatrix ω ρ x Ns ξ).toEuclideanLin m₀)
        (circularStackedMatrix ω ρ x Ns ξ * Γ₀ * (circularStackedMatrix ω ρ x Ns ξ)ᵀ +
          isotropicNoiseCov (Fin k × Fin Ns) η)) =
      ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_def]
  exact ProbabilityTheory.integral_toReal_klDiv_bayesLinearPost_eq_bayesExpectedInfoGain m₀
    (circularStackedMatrix ω ρ x Ns ξ) hΓ₀ (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη)
/-- Minimizing `bayesDOptCriterion` on `S` is equivalent to maximizing `bayesExpectedInfoGain Γ₀`
on `S`. -/
theorem isMinOn_bayesDOptCriterion_iff_isMaxOn_bayesExpectedInfoGain
    (Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (Ns : ℕ) (η : ℝ) (S : Set (EuclideanSpace ℝ (Fin (2 * k))))
    (ξ₀ : EuclideanSpace ℝ (Fin (2 * k))) :
    IsMinOn (fun ξ ↦ ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ)) S ξ₀ ↔
      IsMaxOn
        (fun ξ ↦ ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ))
        S ξ₀ := by
  constructor <;> intro h ξ hξ
  · have hle : ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ₀) ≤
        ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ) := h hξ
    change ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ) ≤
      ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ₀)
    rw [ProbabilityTheory.bayesExpectedInfoGain_def, ProbabilityTheory.bayesExpectedInfoGain_def]
    linarith
  · have hle : ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ) ≤
        ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ₀) := h hξ
    rw [ProbabilityTheory.bayesExpectedInfoGain_def,
      ProbabilityTheory.bayesExpectedInfoGain_def] at hle
    change ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ₀) ≤
      ProbabilityTheory.bayesDOptCriterion (circularPostCov Γ₀ ω ρ x Ns η ξ)
    linarith
/-- Global maximizer attainment on `Set.univ` (attained inside `[0, 2π]^{2k}`) for the scaled
circular expected information gain when `Γ₀.PosDef`, `0 < ρ`, `0 < η`, and `∀ j, ‖x j‖ ≤ ρ`. -/
theorem exists_isMaxOn_bayesExpectedInfoGain_circularPostCov {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hΓ₀ : Γ₀.PosDef) (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {x : Fin Nc → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j, ‖x j‖ ≤ ρ) (Ns : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ξ_opt : EuclideanSpace ℝ (Fin (2 * k)), ξ_opt ∈ periodicDesignCube k ∧
      IsMaxOn
        (fun ξ ↦ ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ))
        Set.univ ξ_opt := by
  obtain ⟨ξ_opt, hmem, hmin⟩ := exists_isMinOn_bayesDOptCriterion_circularPostCov hΓ₀ ω hρ hx Ns hη
  exact ⟨ξ_opt, hmem,
    (isMinOn_bayesDOptCriterion_iff_isMaxOn_bayesExpectedInfoGain Γ₀ ω ρ x Ns η Set.univ ξ_opt).mp
      hmin⟩
private lemma bayesExpectedInfoGain_pos_of_obs_ne_zero {nx ny : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype ny] [DecidableEq ny] {Γ₀ : Matrix nx nx ℝ} {K : Matrix ny nx ℝ}
    {Γₙ : Matrix ny ny ℝ} (hΓ₀ : Γ₀.PosDef) (hΓₙ : Γₙ.PosDef) (hK : K ≠ 0) :
    0 < ProbabilityTheory.bayesExpectedInfoGain Γ₀
      (ProbabilityTheory.bayesLinearPostCov Γ₀ K Γₙ) := by
  set P := ProbabilityTheory.bayesLinearPostCov Γ₀ K Γₙ
  have hP : P.PosDef := ProbabilityTheory.posDef_bayesLinearPostCov K hΓ₀ hΓₙ
  have hP_ne : P ≠ Γ₀ := fun heq ↦ by
    have hprec := ProbabilityTheory.inv_bayesLinearPostCov_eq_precision K hΓ₀ hΓₙ
    rw [show ProbabilityTheory.bayesLinearPostCov Γ₀ K Γₙ = P from rfl, heq] at hprec
    have hzero : Kᵀ * Γₙ⁻¹ * K = 0 := by
      have h := congrArg (fun M ↦ -Γ₀⁻¹ + M) hprec; simpa using h.symm
    obtain ⟨i₀, hrow⟩ := Function.ne_iff.mp hK; obtain ⟨j₀, hij₀⟩ := Function.ne_iff.mp hrow
    let ej : nx → ℝ := Pi.single j₀ 1
    have hKej_ne : K *ᵥ ej ≠ 0 := fun h0 ↦ hij₀ (by simpa [ej, Matrix.mulVec] using congrFun h0 i₀)
    have hpos := hΓₙ.inv.dotProduct_mulVec_pos hKej_ne
    have hdot_eq : star (K *ᵥ ej) ⬝ᵥ (Γₙ⁻¹ *ᵥ (K *ᵥ ej)) =
        star ej ⬝ᵥ ((Kᵀ * Γₙ⁻¹ * K) *ᵥ ej) := by
      simp only [star_trivial, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
    rw [hdot_eq, hzero, Matrix.zero_mulVec, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  set Q : Matrix nx nx ℝ := (2⁻¹ : ℝ) • P + (2⁻¹ : ℝ) • Γ₀
  have hconv := ProbabilityTheory.strictConcaveOn_bayesDOptCriterion_posDef (nx := nx)
  have hQ_pd : Q.PosDef := hconv.1 hP hΓ₀ (by positivity) (by positivity) (by norm_num)
  have hstrict : 2⁻¹ * ProbabilityTheory.bayesDOptCriterion P +
      2⁻¹ * ProbabilityTheory.bayesDOptCriterion Γ₀ < ProbabilityTheory.bayesDOptCriterion Q :=
    hconv.2 hP hΓ₀ hP_ne (by positivity) (by positivity) (by norm_num)
  have hsub_Q : (Γ₀ - Q).PosSemidef := by
    have hrew : Γ₀ - Q = (2⁻¹ : ℝ) • (Γ₀ - P) := by
      dsimp [Q]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hrew]
    exact (ProbabilityTheory.posSemidef_sub_bayesLinearPostCov K hΓ₀.posSemidef hΓₙ).smul
      (by positivity)
  have hQ_le : Q.det ≤ Γ₀.det := hQ_pd.posSemidef.det_le_det (Matrix.le_iff.mpr hsub_Q)
  have hlog_le : ProbabilityTheory.bayesDOptCriterion Q ≤ Real.log Γ₀.det := by
    rw [ProbabilityTheory.bayesDOptCriterion_def]; exact Real.log_le_log hQ_pd.det_pos hQ_le
  rw [ProbabilityTheory.bayesExpectedInfoGain_def]
  simp only [ProbabilityTheory.bayesDOptCriterion_def] at hstrict hlog_le ⊢; linarith
/-- Strict positivity `0 < bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ)` whenever
`Γ₀.PosDef`, `0 < η`, and `circularStackedMatrix ω ρ x Ns ξ ≠ 0`. -/
theorem bayesExpectedInfoGain_circularPostCov_pos_of_ne_zero {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (hΓ₀ : Γ₀.PosDef) (ω ρ : ℝ) (x : Fin Nc → EuclideanSpace ℝ (Fin 2)) (Ns : ℕ) {η : ℝ}
    (hη : 0 < η) {ξ : EuclideanSpace ℝ (Fin (2 * k))} (hK : circularStackedMatrix ω ρ x Ns ξ ≠ 0) :
    0 < ProbabilityTheory.bayesExpectedInfoGain Γ₀ (circularPostCov Γ₀ ω ρ x Ns η ξ) := by
  rw [circularPostCov_def]
  exact bayesExpectedInfoGain_pos_of_obs_ne_zero hΓ₀
    (posDef_isotropicNoiseCov (Fin k × Fin Ns) hη) hK
/-- Algebraic characterization of the self-referential equation
`f ξ = 2⁻¹ * (Real.log Γ₀.det - f ξ)`: any solution `f : α → ℝ` is identically equal to the
design-independent constant `3⁻¹ * Real.log Γ₀.det`. -/
theorem erratum_self_referential_scaled_d_opt_iff_const {α n : Type*} [Fintype n] [DecidableEq n]
    (Γ₀ : Matrix n n ℝ) (f : α → ℝ) :
    (∀ ξ : α, f ξ = 2⁻¹ * (Real.log Γ₀.det - f ξ)) ↔
      ∀ ξ : α, f ξ = 3⁻¹ * Real.log Γ₀.det := by
  constructor <;> intro h ξ <;> have hξ := h ξ <;> linarith

/-- **Counterexample to Self-Referential Scaled Information Gain**:
on a two-pixel (`Nc = 2`) circular MRXI configuration (`ρ = 1 / 2`, `η = 1`, `γ = 1`,
`ℓ = 3 / 20`, `Ns = 36`, `k = 10`) with distinct pixels in `planarDiskDomain ρ`,
`(gaussianRBFCov 1 ℓ x).PosDef`, `0 < EIG(0)`, `3⁻¹ * Real.log Γ₀.det < 0`, and the expected
information gain refutes the self-referential identity while exhibiting strict `ξ`-variation
(`EIG(ξ₁) = 0 < EIG(ξ₀)`) for all `γ' > 0`, `ℓ' > 0`, and `η' > 0`. -/
theorem erratum_scaled_d_optimal_self_reference_disproof :
    ∃ (ρ η ℓ ω : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ 0 < η ∧ 0 < ℓ ∧ 0 < ω ∧ Function.Injective x ∧
      (∀ j : Fin 2, x j ∈ planarDiskDomain ρ) ∧ (gaussianRBFCov 1 ℓ x).PosDef ∧
      0 < ProbabilityTheory.bayesExpectedInfoGain (gaussianRBFCov 1 ℓ x)
        (circularPostCov (gaussianRBFCov 1 ℓ x) ω ρ x 36 η (0 : EuclideanSpace ℝ (Fin (2 * 10)))) ∧
      3⁻¹ * Real.log (gaussianRBFCov 1 ℓ x).det < 0 ∧
      ¬ (∀ ξ : EuclideanSpace ℝ (Fin (2 * 10)),
          ProbabilityTheory.bayesExpectedInfoGain (gaussianRBFCov 1 ℓ x)
              (circularPostCov (gaussianRBFCov 1 ℓ x) ω ρ x 36 η ξ) =
            2⁻¹ * (Real.log (gaussianRBFCov 1 ℓ x).det -
              ProbabilityTheory.bayesExpectedInfoGain (gaussianRBFCov 1 ℓ x)
                (circularPostCov (gaussianRBFCov 1 ℓ x) ω ρ x 36 η ξ))) ∧
      (∀ (γ' ℓ' η' : ℝ), 0 < γ' → 0 < ℓ' → 0 < η' →
        ∃ ξ₀ ξ₁ : EuclideanSpace ℝ (Fin (2 * 1)),
          ProbabilityTheory.bayesExpectedInfoGain (gaussianRBFCov γ' ℓ' x)
              (circularPostCov (gaussianRBFCov γ' ℓ' x) ω ρ x 1 η' ξ₁) = 0 ∧
          0 < ProbabilityTheory.bayesExpectedInfoGain (gaussianRBFCov γ' ℓ' x)
              (circularPostCov (gaussianRBFCov γ' ℓ' x) ω ρ x 1 η' ξ₀)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, (1 / 4 : ℝ) • e₀]
  have hu0 : unitCircleVec 0 = e₀ := by ext i; fin_cases i <;> simp [unitCircleVec_def, e₀]
  have hu_pi2 : unitCircleVec (Real.pi / 2) = e₁ := by
    ext i; fin_cases i <;> simp [unitCircleVec_def, e₁]
  have he₀_norm : ‖e₀‖ = 1 := by rw [← hu0, norm_unitCircleVec]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₀₁_ortho : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; have h0 := congrArg (fun v ↦ v 0) hij; simp [x, e₀] at h0)
  have hx_mem : ∀ j : Fin 2, x j ∈ planarDiskDomain (1 / 2) := fun j ↦ by
    rw [mem_planarDiskDomain_iff]; (fin_cases j <;> simp [x, norm_smul, he₀_norm]); norm_num
  have hΓ₀_pd : (gaussianRBFCov 1 (3 / 20) x).PosDef :=
    posDef_gaussianRBFCov one_pos (by norm_num) hx_inj
  have hdip_e₀ : dipoleTensor e₀ e₀ = (2 : ℝ) • e₀ := by
    rw [dipoleTensor_apply, he₀_inner, he₀_norm]; module
  have hK_entry_ne : ∀ Ns k : ℕ, (hm : 0 < k) → (hi : 0 < Ns) →
      circularStackedMatrix 1 (1 / 2) x Ns (0 : EuclideanSpace ℝ (Fin (2 * k)))
        (⟨0, hm⟩, ⟨0, hi⟩) 0 ≠ 0 := fun Ns k hm hi ↦ by
    simp only [circularStackedMatrix_apply, mrxiSingleMatrix_apply, mrxiPixelVec_apply,
      angularDesignVec_apply, angularActivation_fst, angularActivation_snd,
      equiangularSensorPos_def, equiangularSensorDir_def, WithLp.ofLp_zero, Pi.zero_apply,
      Fin.val_mk, Nat.cast_zero, mul_zero, zero_div, hu0, one_mul, mrxiKernel_apply]
    rw [show x 0 = 0 from rfl, show (11 / 10 : ℝ) * (1 / 2) = 11 / 20 by norm_num, zero_sub,
      sub_zero, dipoleTensor_neg, dipoleTensor_smul_pos (by norm_num : (0 : ℝ) < 11 / 20)]
    simp only [smul_apply, map_smul, hdip_e₀, smul_smul, inner_neg_left, inner_smul_right,
      he₀_inner]; norm_num
  have heig_pos : 0 < ProbabilityTheory.bayesExpectedInfoGain (gaussianRBFCov 1 (3 / 20) x)
      (circularPostCov (gaussianRBFCov 1 (3 / 20) x) 1 (1 / 2) x 36 1 0) :=
    bayesExpectedInfoGain_circularPostCov_pos_of_ne_zero hΓ₀_pd 1 (1 / 2) x 36 one_pos
      (fun h0 ↦ hK_entry_ne 36 10 (by omega) (by omega) (by rw [h0]; rfl))
  have hlog_neg : 3⁻¹ * Real.log (gaussianRBFCov 1 (3 / 20) x).det < 0 := by
    let r : ℝ := Real.exp (-‖x 0 - x 1‖ ^ 2 / (2 * (3 / 20 : ℝ) ^ 2))
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    have hdet : (gaussianRBFCov 1 (3 / 20) x).det = 1 - r ^ 2 := by
      rw [Matrix.det_fin_two]; simp only [gaussianRBFCov_apply, norm_sub_rev (x 1) (x 0)]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero, mul_one, one_pow, one_mul]
      change 1 - r * r = 1 - r ^ 2; ring
    have hdet_lt : (gaussianRBFCov 1 (3 / 20) x).det < 1 := by rw [hdet]; linarith
    linarith [Real.log_neg hΓ₀_pd.det_pos hdet_lt]
  refine ⟨1 / 2, 1, 3 / 20, 1, x, by norm_num, one_pos, by norm_num, one_pos, hx_inj, hx_mem,
    hΓ₀_pd, heig_pos, hlog_neg,
    fun hall ↦ by linarith [(erratum_self_referential_scaled_d_opt_iff_const _ _).mp hall 0], ?_⟩
  intro γ' ℓ' η' hγ' hℓ' hη'
  let ξ₁ : EuclideanSpace ℝ (Fin (2 * 1)) := !₂[0, Real.pi / 2]
  refine ⟨0, ξ₁, ?_, bayesExpectedInfoGain_circularPostCov_pos_of_ne_zero
    (posDef_gaussianRBFCov hγ' hℓ' hx_inj) 1 (1 / 2) x 1 hη'
    (fun h0 ↦ hK_entry_ne 1 1 (by omega) (by omega) (by rw [h0]; rfl))⟩
  have hK_zero : circularStackedMatrix 1 (1 / 2) x 1 ξ₁ = 0 := by
    ext ⟨m, i⟩ j; fin_cases m; fin_cases i
    simp only [circularStackedMatrix_apply, mrxiSingleMatrix_apply, mrxiPixelVec_apply,
      angularDesignVec_apply, angularActivation_fst, angularActivation_snd,
      equiangularSensorPos_def, equiangularSensorDir_def, Matrix.zero_apply]
    have hxi₁0 : ξ₁.ofLp ⟨2 * 0, by omega⟩ = 0 := rfl
    have hxi₁1 : ξ₁.ofLp ⟨2 * 0 + 1, by omega⟩ = Real.pi / 2 := rfl
    rw [hxi₁0, hxi₁1]
    simp only [Nat.cast_zero, mul_zero, zero_div, hu0, hu_pi2, one_mul, mrxiKernel_apply]
    obtain ⟨c₁, c₂, hc₁, hc₂⟩ : ∃ c₁ c₂ : ℝ, x j - ((11 / 10 : ℝ) * (1 / 2)) • e₀ = c₁ • e₀ ∧
        ((11 / 10 : ℝ) * (1 / 2)) • e₀ - x j = c₂ • e₀ := by
      fin_cases j
      · exact ⟨-(11 / 20), 11 / 20, by simp [x]; module, by simp [x]; module⟩
      · exact ⟨-3 / 10, 3 / 10, by simp [x]; module, by simp [x]; module⟩
    have hd₁ : dipoleTensor (c₁ • e₀) e₁ = (-(1 / ‖c₁ • e₀‖ ^ 3)) • e₁ := by
      rw [dipoleTensor_apply, inner_smul_left, he₀₁_ortho]; simp
    rw [hc₁, hc₂, hd₁, map_smul, dipoleTensor_apply, inner_smul_left, he₀₁_ortho]
    simp [inner_smul_right, he₀₁_ortho]
  rw [circularPostCov_def, hK_zero, ProbabilityTheory.bayesLinearPostCov_zero_obs,
    ProbabilityTheory.bayesExpectedInfoGain_self]
end ScaledInfoGainAndErratum
end Papers.arxiv_2305_19940
