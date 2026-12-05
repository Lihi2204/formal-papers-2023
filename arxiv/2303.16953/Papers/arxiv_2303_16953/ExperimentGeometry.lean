module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peijun Li, Ying Liang, Yuliang Wang, "A
   data-assisted two-stage method for the inverse random source problem", arXiv:2303.16953 (v1),
   https://arxiv.org/abs/2303.16953v1, DOI: https://doi.org/10.1137/23M1562561. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_16953.ForwardProblem
public import Papers.arxiv_2303_16953.NeuralStage

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import Mathlib.Probability.Moments.Variance

/-!
# Numerical Experiment Geometry, Benchmark Source Profiles, and End-to-End Domain Witness

This module formalizes the computational domain geometry, sensor configuration, benchmark source
and medium profiles, and `L¹` relative reconstruction error metric of Section 5 of Peijun Li, Ying
Liang, and Yuliang Wang, *A data-assisted two-stage method for the inverse random source problem*
(`arXiv:2303.16953v1`), under standard Lean axioms, culminating in a joint end-to-end
intended-domain non-vacuity witness across the forward stochastic Helmholtz model and stage-two
neural architectures.

## Main declarations

- `Papers.arxiv_2303_16953.sourceSquare`, `Papers.arxiv_2303_16953.pmlSquare`,
  `Papers.arxiv_2303_16953.pmlInteriorSquare`, `Papers.arxiv_2303_16953.pmlThickness`,
  `Papers.arxiv_2303_16953.measurementRadius`, `Papers.arxiv_2303_16953.numSensors`,
  `Papers.arxiv_2303_16953.experimentWavenumber`, `Papers.arxiv_2303_16953.experimentSensor`:
  source square `[-1, 1]²`, PML domain `[-3, 3]²` with `[-2.5, 2.5]²` physical interior, `5`
  wavenumbers `κ_j = (0.5 + j)π`, and `32` uniform boundary sensors on `Γ_2`.
- `Papers.arxiv_2303_16953.hExpr`, `Papers.arxiv_2303_16953.etaBaseQ`,
  `Papers.arxiv_2303_16953.etaExpr`, `Papers.arxiv_2303_16953.successiveThreeDiskProfile`,
  `Papers.arxiv_2303_16953.threeDiskMeanSource`,
  `Papers.arxiv_2303_16953.threeDiskStdDevSource`: smooth positive profile `h`, inhomogeneous
  medium profile `η(x) = q(3x₁, 3x₂)`, and stepwise three-disk piecewise source profiles.
- `Papers.arxiv_2303_16953.closure_sourceSquare_subset_ball_two`,
  `Papers.arxiv_2303_16953.closedBall_subset_sourceSquare`,
  `Papers.arxiv_2303_16953.measurementCircle_two_subset_pmlInterior`: geometric inclusions
  `D_l ⊆ [-1, 1]² ⊂ B_2` and `Γ_2 ⊆ [-2.5, 2.5]² ⊆ [-3, 3]²`.
- `Papers.arxiv_2303_16953.l1RelativeError`,
  `Papers.arxiv_2303_16953.neuralStage_intended_domain_witness`: relative `L¹` reconstruction
  error metric and joint end-to-end intended-domain non-vacuity theorem.

## Source correspondence

- `paper.tex` (`arXiv:2303.16953v1`):
  - Section 5.1 (, Preparation for training, lines 592–634, and Figure 4
    ):
    - Random three-disk inclusions `D_l ⊆ D = [-1, 1]²` with `r_l ∈ [0.2, 0.4]` and
      `a_l, b_l ∈ [-1 + r_l, 1 - r_l]`, and successive piecewise values `l` and `1 + l/2`
      (lines 594, 622): `sourceSquare`, `closedBall_subset_sourceSquare`,
      `successiveThreeDiskProfile`, `threeDiskMeanSource`, `threeDiskStdDevSource`,
      `memLp_successiveThreeDiskProfile`.
    -  (lines 595–597): `hExpr`, `hExpr_pos`, `continuous_hExpr`,
      `memLp_hExpr_sourceSquare`.
    - Inhomogeneous permittivity `η(x) = q(3x₁, 3x₂)` (lines 624–628): `etaBaseQ`, `etaExpr`,
      `continuous_etaExpr`.
    - PML computational domain `[-3, 3]²` (thickness `0.5`), `32` uniform sensors on `Γ_2`, and
      `5` wavenumbers `κ_j = (0.5 + j)π` (lines 631–632): `pmlSquare`, `pmlThickness`,
      `pmlInteriorSquare`, `measurementRadius`, `numSensors`, `experimentWavenumber`,
      `experimentSensor`, `closure_sourceSquare_subset_ball_two`,
      `measurementCircle_two_subset_pmlInterior`.
  - Sections 5.2–5.4 (Configurations and relative `L¹` error, lines 636–652):
    - Configuration constants (`64 × 64`, `γ = 10⁻⁸`, `s_PCA = 1000`, `s_DMD = 100`, `λ = 10`,
      `M = 1600`): `experimentGridSize`, `experimentGamma`, `experimentSPCA`, `experimentSDMD`,
      `experimentLambda`, `experimentTrainSize`, `experimentOuterLoops`.
    - Relative `L¹` error metric (line 651): `l1RelativeError`, `l1RelativeError_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16953

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

/-! ### 1. Computational Domains, Sensor Geometry, and Source Formulas -/

/-- Source support square `D = [-1, 1] × [-1, 1]`. -/
def sourceSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional expansion of `sourceSquare`. -/
theorem sourceSquare_def : sourceSquare =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

/-- Membership characterization for `sourceSquare`. -/
@[simp, grind =]
theorem mem_sourceSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sourceSquare ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Truncated computational domain `[-3, 3] × [-3, 3]` with PML absorbing layer. -/
def pmlSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-3 : ℝ) 3}

/-- Definitional expansion of `pmlSquare`. -/
theorem pmlSquare_def : pmlSquare =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-3 : ℝ) 3} := by rfl

/-- Membership characterization for `pmlSquare`. -/
@[simp, grind =]
theorem mem_pmlSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ pmlSquare ↔ x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-3 : ℝ) 3 := by rfl

/-- PML layer thickness (`0.5`, leaving physical interior `[-2.5, 2.5]²`). -/
def pmlThickness : ℝ := 0.5

/-- Measurement circle radius (`R = 2`). -/
def measurementRadius : ℝ := 2

/-- Number of uniformly spaced boundary sensors on `Γ_2` (`32`). -/
def numSensors : ℕ := 32

/-- Uniform spatial sampling grid resolution `64 × 64` on `[-1, 1]²`. -/
def experimentGridSize : ℕ := 64

/-- Kaczmarz regularization constant `γ = 10⁻⁸`. -/
def experimentGamma : ℝ := 1e-8

/-- Reduced PCA subspace dimension `s_PCA = 1000`. -/
def experimentSPCA : ℕ := 1000

/-- Reduced DMD subspace dimension `s_DMD = 100`. -/
def experimentSDMD : ℕ := 100

/-- Pix2pix `L¹` reconstruction loss weight `λ = 10`. -/
def experimentLambda : ℝ := 10

/-- Baseline training dataset size `M = 1600`. -/
def experimentTrainSize : ℕ := 1600

/-- Number of outer Kaczmarz loops (`1`). -/
def experimentOuterLoops : ℕ := 1

/-- Five experimental wavenumbers `κ_j = (0.5 + j)π` for `j = 0, 1, 2, 3, 4`. -/
noncomputable def experimentWavenumber (j : Fin 5) : ℝ := ((0.5 : ℝ) + (j : ℝ)) * π

/-- Definitional expansion of `experimentWavenumber`. -/
theorem experimentWavenumber_def :
    experimentWavenumber = fun j : Fin 5 ↦ ((0.5 : ℝ) + (j : ℝ)) * π := by rfl

/-- Pointwise evaluation of `experimentWavenumber`. -/
@[simp, grind =]
theorem experimentWavenumber_apply (j : Fin 5) :
    experimentWavenumber j = ((0.5 : ℝ) + (j : ℝ)) * π := by rfl

/-- Positivity of all five experimental wavenumbers `κ_j > 0`. -/
theorem experimentWavenumber_pos (j : Fin 5) : 0 < experimentWavenumber j := by
  rw [experimentWavenumber_apply]
  exact mul_pos (by linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg _]) Real.pi_pos

/-- Uniformly distributed boundary measurement sensors
`x_j = 2 (cos(2π j / 32), sin(2π j / 32))` for `j : Fin 32`. -/
noncomputable def experimentSensor (j : Fin 32) : EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk (2 * Real.cos (2 * π * (j : ℝ) / 32))
    (2 * Real.sin (2 * π * (j : ℝ) / 32))

/-- Definitional expansion of `experimentSensor`. -/
theorem experimentSensor_def (j : Fin 32) :
    experimentSensor j = Elasticity.planarRealVecMk (2 * Real.cos (2 * π * (j : ℝ) / 32))
      (2 * Real.sin (2 * π * (j : ℝ) / 32)) := by rfl

/-- Every experimental sensor `experimentSensor j` has Euclidean norm `2`. -/
theorem norm_experimentSensor (j : Fin 32) : ‖experimentSensor j‖ = 2 := by
  have hsq : ‖experimentSensor j‖ ^ 2 = (2 : ℝ) ^ 2 := by
    rw [experimentSensor_def, Elasticity.norm_sq_planarRealVecMk]
    linear_combination 4 * Real.cos_sq_add_sin_sq (2 * π * (j : ℝ) / 32)
  nlinarith [norm_nonneg (experimentSensor j)]

/-- Every experimental sensor `experimentSensor j` lies on the measurement circle `Γ_2`. -/
theorem experimentSensor_mem_measurementCircle (j : Fin 32) :
    experimentSensor j ∈ measurementCircle 2 :=
  mem_measurementCircle_iff.mpr (norm_experimentSensor j)

/-- Smooth benchmark source standard-deviation profile
`h(x) = 0.6 exp(-8 [(x₁² + x₂²)^{3/2} - 0.75 (x₁² + x₂²)])`. -/
noncomputable def hExpr (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0.6 * Real.exp (-8 * ((x 0 ^ 2 + x 1 ^ 2) ^ ((3 : ℝ) / 2) - 0.75 * (x 0 ^ 2 + x 1 ^ 2)))

/-- Definitional expansion of `hExpr`. -/
theorem hExpr_def (x : EuclideanSpace ℝ (Fin 2)) :
    hExpr x = 0.6 * Real.exp (-8 * ((x 0 ^ 2 + x 1 ^ 2) ^ ((3 : ℝ) / 2) -
      0.75 * (x 0 ^ 2 + x 1 ^ 2))) := by rfl

/-- Strict positivity `0 < hExpr x` everywhere on `ℝ²`. -/
theorem hExpr_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < hExpr x := by
  rw [hExpr_def]; exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Continuity of `hExpr` on `ℝ²`. -/
theorem continuous_hExpr : Continuous hExpr := by
  unfold hExpr
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hrad : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2 :=
    (h0.pow 2).add (h1.pow 2)
  have hrpow : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 ^ 2 + x 1 ^ 2) ^ ((3 : ℝ) / 2) :=
    hrad.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (hrpow.sub (continuous_const.mul hrad))))

/-- Base function `q(x)` defining the inhomogeneous medium perturbation `η(x) = q(3x₁, 3x₂)`. -/
noncomputable def etaBaseQ (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0.5 * (0.3 * (1 - x 0) ^ 2 * Real.exp (-x 0 ^ 2 - (x 1 + 1) ^ 2) -
    (0.2 * x 0 - x 0 ^ 3 - x 1 ^ 5) * Real.exp (-x 0 ^ 2 - x 1 ^ 2) -
    0.03 * Real.exp (-(x 0 + 1) ^ 2 - x 1 ^ 2))

/-- Definitional expansion of `etaBaseQ`. -/
theorem etaBaseQ_def (x : EuclideanSpace ℝ (Fin 2)) :
    etaBaseQ x = 0.5 * (0.3 * (1 - x 0) ^ 2 * Real.exp (-x 0 ^ 2 - (x 1 + 1) ^ 2) -
      (0.2 * x 0 - x 0 ^ 3 - x 1 ^ 5) * Real.exp (-x 0 ^ 2 - x 1 ^ 2) -
      0.03 * Real.exp (-(x 0 + 1) ^ 2 - x 1 ^ 2)) := by rfl

/-- Inhomogeneous medium relative permittivity perturbation `η(x) = q(3x₁, 3x₂)`. -/
noncomputable def etaExpr (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  etaBaseQ (Elasticity.planarRealVecMk (3 * x 0) (3 * x 1))

/-- Definitional expansion of `etaExpr`. -/
theorem etaExpr_def (x : EuclideanSpace ℝ (Fin 2)) :
    etaExpr x = etaBaseQ (Elasticity.planarRealVecMk (3 * x 0) (3 * x 1)) := by rfl

/-- Continuity of `etaExpr` on `ℝ²`. -/
theorem continuous_etaExpr : Continuous etaExpr := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hq : Continuous etaBaseQ := by
    unfold etaBaseQ
    fun_prop
  have hscale : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      Elasticity.planarRealVecMk (3 * x 0) (3 * x 1) := by
    simp only [Elasticity.planarRealVecMk_def]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_const.mul h0
    · exact continuous_const.mul h1
  exact hq.comp hscale

/-- Successive three-disk piecewise profile: vanishes outside `D₁ ∪ D₂ ∪ D₃` and is successively
assigned `v₁` on `D₁`, `v₂` on `D₂`, and `v₃` on `D₃`. -/
noncomputable def successiveThreeDiskProfile
    (D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))) (v₁ v₂ v₃ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ := by
  classical
  exact D₃.piecewise (fun _ ↦ v₃)
    (D₂.piecewise (fun _ ↦ v₂) (D₁.piecewise (fun _ ↦ v₁) (fun _ ↦ (0 : ℝ))))

/-- Three-disk benchmark mean source `g` (`v₁ = 1, v₂ = 2, v₃ = 3`). -/
noncomputable def threeDiskMeanSource
    (D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  successiveThreeDiskProfile D₁ D₂ D₃ 1 2 3

/-- Three-disk benchmark standard-deviation source `h` (`v₁ = 1.5, v₂ = 2.0, v₃ = 2.5`). -/
noncomputable def threeDiskStdDevSource
    (D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  successiveThreeDiskProfile D₁ D₂ D₃ 1.5 2.0 2.5

/-- Evaluation of `successiveThreeDiskProfile` at a point `x ∈ D₃`. -/
theorem successiveThreeDiskProfile_of_mem_third {D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ v₃ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx₃ : x ∈ D₃) :
    successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃ x = v₃ := by
  classical
  unfold successiveThreeDiskProfile
  exact Set.piecewise_eq_of_mem _ _ _ hx₃

/-- Evaluation of `successiveThreeDiskProfile` at a point `x ∈ D₂ \ D₃`. -/
theorem successiveThreeDiskProfile_of_mem_second_not_third
    {D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))} {v₁ v₂ v₃ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx₂ : x ∈ D₂) (hx₃ : x ∉ D₃) :
    successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃ x = v₂ := by
  classical
  unfold successiveThreeDiskProfile
  rw [Set.piecewise_eq_of_notMem _ _ _ hx₃, Set.piecewise_eq_of_mem _ _ _ hx₂]

/-- Evaluation of `successiveThreeDiskProfile` at a point `x ∈ D₁ \ (D₂ ∪ D₃)`. -/
theorem successiveThreeDiskProfile_of_mem_first_only
    {D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))} {v₁ v₂ v₃ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx₁ : x ∈ D₁) (hx₂ : x ∉ D₂) (hx₃ : x ∉ D₃) :
    successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃ x = v₁ := by
  classical
  unfold successiveThreeDiskProfile
  rw [Set.piecewise_eq_of_notMem _ _ _ hx₃, Set.piecewise_eq_of_notMem _ _ _ hx₂,
    Set.piecewise_eq_of_mem _ _ _ hx₁]

/-- Evaluation of `successiveThreeDiskProfile` outside `D₁ ∪ D₂ ∪ D₃`. -/
theorem successiveThreeDiskProfile_of_not_mem {D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ v₃ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx₁ : x ∉ D₁) (hx₂ : x ∉ D₂) (hx₃ : x ∉ D₃) :
    successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃ x = 0 := by
  classical
  unfold successiveThreeDiskProfile
  rw [Set.piecewise_eq_of_notMem _ _ _ hx₃, Set.piecewise_eq_of_notMem _ _ _ hx₂,
    Set.piecewise_eq_of_notMem _ _ _ hx₁]

/-- Pointwise norm bound on `successiveThreeDiskProfile`. -/
theorem norm_successiveThreeDiskProfile_le
    (D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))) (v₁ v₂ v₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃ x‖ ≤ max |v₁| (max |v₂| |v₃|) := by
  classical
  by_cases hx₃ : x ∈ D₃
  · rw [successiveThreeDiskProfile_of_mem_third hx₃, Real.norm_eq_abs]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  · by_cases hx₂ : x ∈ D₂
    · rw [successiveThreeDiskProfile_of_mem_second_not_third hx₂ hx₃, Real.norm_eq_abs]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · by_cases hx₁ : x ∈ D₁
      · rw [successiveThreeDiskProfile_of_mem_first_only hx₁ hx₂ hx₃, Real.norm_eq_abs]
        exact le_max_left _ _
      · rw [successiveThreeDiskProfile_of_not_mem hx₁ hx₂ hx₃, norm_zero]
        exact le_trans (abs_nonneg v₁) (le_max_left _ _)

/-- Measurability of `successiveThreeDiskProfile` whenever `D₁`, `D₂`, and `D₃` are measurable. -/
theorem measurable_successiveThreeDiskProfile {D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) (hD₃ : MeasurableSet D₃) (v₁ v₂ v₃ : ℝ) :
    Measurable (successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃) := by
  classical
  unfold successiveThreeDiskProfile
  exact measurable_const.piecewise hD₃
    (measurable_const.piecewise hD₂ (measurable_const.piecewise hD₁ measurable_const))

/-- `L²` membership of `successiveThreeDiskProfile` on `volume.restrict D` for bounded `D`. -/
theorem memLp_successiveThreeDiskProfile {D D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_bdd : Bornology.IsBounded D)
    (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) (hD₃ : MeasurableSet D₃) (v₁ v₂ v₃ : ℝ) :
    MemLp (successiveThreeDiskProfile D₁ D₂ D₃ v₁ v₂ v₃) 2 (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hmeas := measurable_successiveThreeDiskProfile hD₁ hD₂ hD₃ v₁ v₂ v₃
  exact MemLp.of_bound hmeas.aestronglyMeasurable (max |v₁| (max |v₂| |v₃|))
    (Filter.Eventually.of_forall (norm_successiveThreeDiskProfile_le D₁ D₂ D₃ v₁ v₂ v₃))

/-- `sourceSquare` (`[-1, 1]²`) is closed in `ℝ²`. -/
theorem isClosed_sourceSquare : IsClosed sourceSquare :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- `sourceSquare` (`[-1, 1]²`) is Borel measurable. -/
theorem measurableSet_sourceSquare : MeasurableSet sourceSquare :=
  isClosed_sourceSquare.measurableSet

/-- `sourceSquare` (`[-1, 1]²`) is bounded in `ℝ²` (contained in `Metric.closedBall 0 2`). -/
theorem isBounded_sourceSquare : Bornology.IsBounded sourceSquare := by
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [mem_sourceSquare_iff, Set.mem_Icc, Set.mem_Icc] at hx; rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← Elasticity.planarRealVecMk_eta x, Elasticity.norm_sq_planarRealVecMk]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

/-- `sourceSquare` (`[-1, 1]²`) is compact in `ℝ²`. -/
theorem isCompact_sourceSquare : IsCompact sourceSquare :=
  Metric.isCompact_of_isClosed_isBounded isClosed_sourceSquare isBounded_sourceSquare

/-- `hExpr` belongs to `L²(sourceSquare)` (`MemLp hExpr 2 (volume.restrict sourceSquare)`). -/
theorem memLp_hExpr_sourceSquare : MemLp hExpr 2 (volume.restrict sourceSquare) := by
  have : IsFiniteMeasure (volume.restrict sourceSquare) :=
    ⟨by simp [isBounded_sourceSquare.measure_lt_top]⟩
  obtain ⟨C, hC⟩ := isCompact_sourceSquare.exists_bound_of_continuousOn
    continuous_hExpr.continuousOn
  refine MemLp.of_bound continuous_hExpr.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_sourceSquare] with x hx; exact hC x hx

/-- Geometric inclusion `closure sourceSquare ⊆ openDisk 2` (`[-1, 1]² ⊂ B_2`). -/
theorem closure_sourceSquare_subset_ball_two : closure sourceSquare ⊆ openDisk 2 := by
  rw [isClosed_sourceSquare.closure_eq]; intro x hx
  rw [mem_sourceSquare_iff, Set.mem_Icc, Set.mem_Icc] at hx; rw [mem_openDisk_iff]
  have hsq : ‖x‖ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Elasticity.planarRealVecMk_eta x, Elasticity.norm_sq_planarRealVecMk]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

/-- Every boundary sensor `experimentSensor j` lies outside `closure sourceSquare`. -/
theorem experimentSensor_not_mem_closure_sourceSquare (j : Fin 32) :
    experimentSensor j ∉ closure sourceSquare :=
  (measurementCircle_disjoint_of_closure_subset closure_sourceSquare_subset_ball_two
    (experimentSensor_mem_measurementCircle j)).1

/-- Random inclusion disk containment: for `r ∈ [0.2, 0.4]` and `a, b ∈ [-1 + r, 1 - r]`,
`Metric.closedBall (a, b) r ⊆ sourceSquare`. -/
theorem closedBall_subset_sourceSquare {r a b : ℝ} (hr : r ∈ Set.Icc (0.2 : ℝ) 0.4)
    (ha : a ∈ Set.Icc (-1 + r) (1 - r)) (hb : b ∈ Set.Icc (-1 + r) (1 - r)) :
    Metric.closedBall (Elasticity.planarRealVecMk a b) r ⊆ sourceSquare := by
  intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hnorm_sq : ‖x - Elasticity.planarRealVecMk a b‖ ^ 2 ≤ r ^ 2 := by
    nlinarith [norm_nonneg (x - Elasticity.planarRealVecMk a b), hr.1]
  have hdecomp : ‖x - Elasticity.planarRealVecMk a b‖ ^ 2 = (x 0 - a) ^ 2 + (x 1 - b) ^ 2 := by
    rw [← Elasticity.planarRealVecMk_eta (x - Elasticity.planarRealVecMk a b),
      Elasticity.norm_sq_planarRealVecMk, PiLp.sub_apply, PiLp.sub_apply,
      Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
  have hx0_abs : |x 0 - a| ≤ r := by
    have h0sq : (x 0 - a) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (x 1 - b)]
    nlinarith [abs_nonneg (x 0 - a), sq_abs (x 0 - a), hr.1]
  have hx1_abs : |x 1 - b| ≤ r := by
    have h1sq : (x 1 - b) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (x 0 - a)]
    nlinarith [abs_nonneg (x 1 - b), sq_abs (x 1 - b), hr.1]
  rw [abs_le] at hx0_abs hx1_abs; rw [mem_sourceSquare_iff, Set.mem_Icc, Set.mem_Icc]
  exact ⟨⟨by linarith [ha.1, hx0_abs.1], by linarith [ha.2, hx0_abs.2]⟩,
    ⟨by linarith [hb.1, hx1_abs.1], by linarith [hb.2, hx1_abs.2]⟩⟩

/-- Physical interior `[-2.5, 2.5] × [-2.5, 2.5]` of the `[-3, 3]²` PML computational domain. -/
def pmlInteriorSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-2.5 : ℝ) 2.5 ∧ x 1 ∈ Set.Icc (-2.5 : ℝ) 2.5}

/-- Definitional expansion of `pmlInteriorSquare`. -/
theorem pmlInteriorSquare_def : pmlInteriorSquare =
    {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-2.5 : ℝ) 2.5 ∧ x 1 ∈ Set.Icc (-2.5 : ℝ) 2.5} := by rfl

/-- Membership characterization for `pmlInteriorSquare`. -/
@[simp, grind =]
theorem mem_pmlInteriorSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ pmlInteriorSquare ↔ x 0 ∈ Set.Icc (-2.5 : ℝ) 2.5 ∧ x 1 ∈ Set.Icc (-2.5 : ℝ) 2.5 := by rfl

/-- Inclusion `measurementCircle 2 ⊆ pmlInteriorSquare ⊆ pmlSquare`. -/
theorem measurementCircle_two_subset_pmlInterior :
    measurementCircle 2 ⊆ pmlInteriorSquare ∧ pmlInteriorSquare ⊆ pmlSquare := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_measurementCircle_iff] at hx
    have hnorm_sq : (x 0) ^ 2 + (x 1) ^ 2 = 4 := by
      have h := congrArg (fun t : ℝ ↦ t ^ 2) hx
      rw [← Elasticity.planarRealVecMk_eta x, Elasticity.norm_sq_planarRealVecMk] at h; linarith
    exact ⟨⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩,
      ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩⟩
  · rcases hx with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 2. Relative `L¹` Error Metric and Joint Intended-Domain Non-Vacuity Witness -/

/-- Discrete relative `L¹` reconstruction error `‖Y - Ŷ‖_{L¹} / ‖Y‖_{L¹}`. -/
noncomputable def l1RelativeError {n : ℕ} (Y Yhat : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matrixL1Norm (Y - Yhat) / matrixL1Norm Y

/-- Definitional expansion of `l1RelativeError`. -/
theorem l1RelativeError_def {n : ℕ} (Y Yhat : Matrix (Fin n) (Fin n) ℝ) :
    l1RelativeError Y Yhat = matrixL1Norm (Y - Yhat) / matrixL1Norm Y := by rfl

/-- Nonnegativity of `l1RelativeError`. -/
theorem l1RelativeError_nonneg {n : ℕ} (Y Yhat : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ l1RelativeError Y Yhat := div_nonneg (matrixL1Norm_nonneg _) (matrixL1Norm_nonneg _)

/-- Exact reconstruction gives `l1RelativeError Y Y = 0`. -/
@[simp]
theorem l1RelativeError_self {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    l1RelativeError Y Y = 0 := by simp [l1RelativeError_def]

/-- Characterization `l1RelativeError Y Yhat = 0 ↔ Yhat = Y` for any nonzero target `Y ≠ 0`. -/
theorem l1RelativeError_eq_zero_iff {n : ℕ} {Y Yhat : Matrix (Fin n) (Fin n) ℝ} (hY : Y ≠ 0) :
    l1RelativeError Y Yhat = 0 ↔ Yhat = Y := by
  have hnorm_ne : matrixL1Norm Y ≠ 0 := mt matrixL1Norm_eq_zero_iff.mp hY
  rw [l1RelativeError_def, div_eq_zero_iff, matrixL1Norm_eq_zero_iff, sub_eq_zero]; tauto

/-- Joint intended-domain non-vacuity witness connecting `ForwardProblem`, `NeuralStage`, and
`ExperimentGeometry` on `sourceSquare = [-1, 1]² ⊂ B_2`, three inclusion disks
`D₁, D₂, D₃ ⊂ sourceSquare` with radii in `[0.2, 0.4]`, piecewise mean profile
`g = threeDiskMeanSource D₁ D₂ D₃`, smooth positive variance profile `h = hExpr`, boundary sensor
`experimentSensor 0 ∈ Γ_2 ⊂ [-2.5, 2.5]² ⊂ pmlSquare`, wavenumber `experimentWavenumber 0 > 0`,
strictly positive mild-solution scattered variance, nonzero `64 × 64` ground-truth grid `Y`,
instantiated `UNetNetwork` and `PatchGANDiscriminator`, nonpositive `cganLoss`, and bounded
`pix2pixLoss`. -/
theorem neuralStage_intended_domain_witness :
    let D := sourceSquare
    let D₁ := Metric.closedBall (Elasticity.planarRealVecMk (-0.4) (-0.3)) 0.25
    let D₂ := Metric.closedBall (Elasticity.planarRealVecMk 0.35 (-0.25)) 0.3
    let D₃ := Metric.closedBall (Elasticity.planarRealVecMk 0.0 0.4) 0.35
    let g := threeDiskMeanSource D₁ D₂ D₃; let h := hExpr
    let x := experimentSensor 0; let κ := experimentWavenumber 0
    D₁ ⊆ D ∧ D₂ ⊆ D ∧ D₃ ⊆ D ∧
      x ∈ measurementCircle 2 ∧ x ∈ pmlInteriorSquare ∧ x ∉ closure D ∧ 0 < κ ∧
      MemLp g 2 (volume.restrict D) ∧ MemLp h 2 (volume.restrict D) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pω : Measure Ω)
        (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)),
        IsIsonormalProcess W Pω ∧
          ∃ (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
            (hh : MemLp h 2 (volume.restrict D)) (hκ : 0 < κ) (hx : x ∉ closure D),
            0 < Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re; Pω] +
              Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im; Pω]) ∧
      ∃ (P : Measure (Matrix (Fin 64) (Fin 64) ℝ × Matrix (Fin 64) (Fin 64) ℝ))
        (X Y : Matrix (Fin 64) (Fin 64) ℝ)
        (net : UNetNetwork) (disc : PatchGANDiscriminator 64),
        IsProbabilityMeasure P ∧ 0 < matrixL1Norm Y ∧
        0 < l1RelativeError Y (net.eval (le_refl 1) X) ∧
        cganLoss P (net.eval (le_refl 1))
          (disc.eval (by omega : 1 ≤ 64) (by omega : 1 ≤ 61)) ≤ 0 ∧
        cganLoss P (net.eval (le_refl 1))
          (disc.eval (by omega : 1 ≤ 64) (by omega : 1 ≤ 61)) ≤
          pix2pixLoss P experimentLambda (net.eval (le_refl 1))
            (disc.eval (by omega : 1 ≤ 64) (by omega : 1 ≤ 61)) := by
  intro D D₁ D₂ D₃ g h x κ
  have hD₁_sub : D₁ ⊆ D := closedBall_subset_sourceSquare ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hD₂_sub : D₂ ⊆ D := closedBall_subset_sourceSquare ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hD₃_sub : D₃ ⊆ D := closedBall_subset_sourceSquare ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hx_mem : x ∈ measurementCircle 2 := experimentSensor_mem_measurementCircle 0
  have hx_pml : x ∈ pmlInteriorSquare := measurementCircle_two_subset_pmlInterior.1 hx_mem
  have hx_not_cl : x ∉ closure D := experimentSensor_not_mem_closure_sourceSquare 0
  have hκ : 0 < κ := experimentWavenumber_pos 0
  have hg : MemLp g 2 (volume.restrict D) := memLp_successiveThreeDiskProfile
    isBounded_sourceSquare measurableSet_closedBall measurableSet_closedBall
    measurableSet_closedBall 1 2 3
  have hh : MemLp h 2 (volume.restrict D) := memLp_hExpr_sourceSquare
  refine ⟨hD₁_sub, hD₂_sub, hD₃_sub, hx_mem, hx_pml, hx_not_cl, hκ, hg, hh, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, Pω, W, hW⟩ := spatialWhiteNoise_exists D
    refine ⟨Ω, mΩ, Pω, W, hW, ⟨measurableSet_sourceSquare, isBounded_sourceSquare, hh, hκ,
      hx_not_cl, ?_⟩⟩
    rw [variance_re_mildHelmholtzField measurableSet_sourceSquare isBounded_sourceSquare hW hh hκ
        hx_not_cl,
      variance_im_mildHelmholtzField measurableSet_sourceSquare isBounded_sourceSquare hW hh hκ
        hx_not_cl]
    have h1 : IntegrableOn (fun y ↦ |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2) D volume := by
      refine (memLp_re_helmholtzGreen2D_mul measurableSet_sourceSquare isBounded_sourceSquare
        hx_not_cl hκ hh).integrable_sq.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_sourceSquare] with y _; rw [mul_pow, sq_abs]
    have h2 : IntegrableOn (fun y ↦ |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2) D volume := by
      refine (memLp_im_helmholtzGreen2D_mul measurableSet_sourceSquare isBounded_sourceSquare
        hx_not_cl hκ hh).integrable_sq.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_sourceSquare] with y _; rw [mul_pow, sq_abs]
    rw [← integral_add h1 h2]
    have hint_norm :
        IntegrableOn (fun y ↦ ‖helmholtzGreen2D κ x y‖ ^ 2 * (h y) ^ 2) D volume := by
      refine Integrable.congr (h1.add h2) ?_
      filter_upwards [ae_restrict_mem measurableSet_sourceSquare] with y _
      change |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2 +
        |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2 = ‖helmholtzGreen2D κ x y‖ ^ 2 * (h y) ^ 2
      rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    have hsum_eq : ∫ y in D, (|(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2 +
          |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2) =
        ∫ y in D, ‖helmholtzGreen2D κ x y‖ ^ 2 * (h y) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_sourceSquare fun y _ ↦ ?_
      rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsum_eq, setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hint_norm]
    have hsupp_sub : D ⊆ Function.support (fun y ↦ ‖helmholtzGreen2D κ x y‖ ^ 2 * (h y) ^ 2) := by
      intro y hy; rw [Function.mem_support]
      have hxy := ne_of_mem_measurementCircle_of_mem_closure closure_sourceSquare_subset_ball_two
        hx_mem (subset_closure hy)
      have hne0 : helmholtzGreen2D κ x y ≠ 0 := by
        rw [helmholtzGreen2D_def]
        exact mul_ne_zero (by simp [Complex.I_ne_zero])
          (Complex.hankelH1Int_ne_zero 0 (mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))))
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0))
        (pow_ne_zero 2 (hExpr_pos y).ne')
    rw [inter_eq_self_of_subset_right hsupp_sub]
    have hball_sub : Metric.closedBall (Elasticity.planarRealVecMk 0 0) 0.3 ⊆ D :=
      closedBall_subset_sourceSquare ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    exact lt_of_lt_of_le (measure_closedBall_pos volume _ (by norm_num)) (measure_mono hball_sub)
  · let Y : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let X : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun i j ↦ if i = j then 0.5 else 0
    let P := Measure.dirac (X, Y)
    let net := UNetNetwork.constantOutputNet 1
    let disc := PatchGANDiscriminator.uniformHalf 64
    have hY_ne : Y ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [Y] at h00
    have hY_pos : 0 < matrixL1Norm Y :=
      lt_of_le_of_ne (matrixL1Norm_nonneg Y) (Ne.symm (mt matrixL1Norm_eq_zero_iff.mp hY_ne))
    have hGX_ne_Y : net.eval (le_refl 1) X ≠ Y := fun heq ↦ by
      have h01 := congrFun (congrFun heq (0 : Fin 64)) (1 : Fin 64)
      dsimp [net] at h01; rw [UNetNetwork.eval_constantOutputNet] at h01; simp [Y] at h01
    refine ⟨P, X, Y, net, disc, Measure.dirac.isProbabilityMeasure, hY_pos,
      lt_of_le_of_ne (l1RelativeError_nonneg Y _)
        (Ne.symm (mt (l1RelativeError_eq_zero_iff hY_ne).mp hGX_ne_Y)),
      cganLoss_nonpos P (net.eval (le_refl 1))
        fun q ↦ disc.eval_mem_Ioo (by omega : 1 ≤ 64) (by omega : 1 ≤ 61) q,
      cganLoss_le_pix2pixLoss P (by norm_num [experimentLambda])
        (net.eval (le_refl 1)) (disc.eval (by omega : 1 ≤ 64) (by omega : 1 ≤ 61))⟩

end Papers.arxiv_2303_16953
