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

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Forward Stochastic 2D Helmholtz Model, Green's Function, and Mild Solution Moments

This module formalizes Section 2 and Section 3.1 of Peijun Li, Ying Liang, and Yuliang Wang,
*A data-assisted two-stage method for the inverse random source problem* (`arXiv:2303.16953v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16953.measurementCircle`, `Papers.arxiv_2303_16953.openDisk`,
  `Papers.arxiv_2303_16953.measurementCircle_disjoint_of_closure_subset`: circular measurement
  boundary `Γ_R` and strict exterior separation from `closure D ⊆ B_R`.
- `Papers.arxiv_2303_16953.SatisfiesDeterministicHelmholtz`,
  `Papers.arxiv_2303_16953.SatisfiesSommerfeldRadiation`,
  `Papers.arxiv_2303_16953.satisfiesSommerfeldRadiation_iff_tendsto_complex`,
  `Papers.arxiv_2303_16953.eq_zero_of_homogeneous_helmholtz_of_sommerfeld`: deterministic 2D
  Helmholtz PDE, outgoing Sommerfeld radiation condition, and Rellich uniqueness.
- `Papers.arxiv_2303_16953.InverseProblemKind`,
  `Papers.arxiv_2303_16953.InverseProblemMatchesEta`,
  `Papers.arxiv_2303_16953.TwoStageReconstructionMap`,
  `Papers.arxiv_2303_16953.twoStageReconstruction_eta_independent`: inverse source regimes
  `IP1`–`IP3` and medium-independence of the two-stage pipeline.
- `Papers.arxiv_2303_16953.helmholtzGreen2D`,
  `Papers.arxiv_2303_16953.helmholtzGreen2D_eq_neg_helmholtzFundSol2D`,
  `Papers.arxiv_2303_16953.helmholtzGreen2D_pde`,
  `Papers.arxiv_2303_16953.exists_norm_helmholtzGreen2D_le_rpow_neg_half`: outgoing 2D Helmholtz
  Green's function `-(i / 4) H_0^{(1)}(κ ‖x - y‖)`, off-diagonal `C²` Helmholtz PDE, and decay.
- `Papers.arxiv_2303_16953.exists_isIsonormalProcess_innerSpace`,
  `Papers.arxiv_2303_16953.spatialWhiteNoise_exists`: infinite-dimensional spatial white noise
  on `Lp ℝ 2 (volume.restrict D)` via Kolmogorov's Gaussian projective limit.
- `Papers.arxiv_2303_16953.mildHelmholtzField`,
  `Papers.arxiv_2303_16953.integral_mildHelmholtzField`,
  `Papers.arxiv_2303_16953.integral_re_mildHelmholtzField`,
  `Papers.arxiv_2303_16953.integral_im_mildHelmholtzField`,
  `Papers.arxiv_2303_16953.variance_re_mildHelmholtzField`,
  `Papers.arxiv_2303_16953.variance_im_mildHelmholtzField`,
  `Papers.arxiv_2303_16953.variance_re_sub_im_mildHelmholtzField`: mild solution and exact
  first- and second-moment Fredholm integral equations of the first kind.
- `Papers.arxiv_2303_16953.forwardModel_intended_domain_witness`: joint intended-domain
  non-vacuity witness on `D = closedBall 0 1 ⊂ B_2` and `x = (2, 0) ∈ Γ_2`.

## Source correspondence

- `paper.tex` (`arXiv:2303.16953v1`):
  - Section 2 (, lines 107–152):
    -  (lines 110–118): `SatisfiesDeterministicHelmholtz`, `openDisk`,
      `measurementCircle`.
    -  (lines 119–122): `SatisfiesSommerfeldRadiation`,
      `satisfiesSommerfeldRadiation_iff_tendsto_complex`,
      `eq_zero_of_homogeneous_helmholtz_of_sommerfeld`.
    - , ,  (Problems IP1–IP3, lines 127–137):
      `InverseProblemKind`, `InverseProblemMatchesEta`.
    - Two-stage pipeline (lines 141–151): `TwoStageReconstructionMap`,
      `twoStageReconstruction_eta_independent`.
  - Section 3.1 (, lines 160–190):
    -  (lines 162–166): `helmholtzGreen2D`, `helmholtzGreen2D_pde`,
      `spatialWhiteNoise_exists`, `mildHelmholtzField`.
    - Unnumbered expectation identity (lines 170–172): `integral_mildHelmholtzField`.
    - ,  (lines 174–177):
      `integral_re_mildHelmholtzField`, `integral_im_mildHelmholtzField`.
    - , ,  (lines 181–188):
      `variance_re_mildHelmholtzField`, `variance_im_mildHelmholtzField`,
      `variance_re_sub_im_mildHelmholtzField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16953

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

/-! ### 1. Planar Domains and Measurement Circle Geometry -/

/-- Circular measurement boundary `Γ_R = {x ∈ ℝ² | ‖x‖ = R}`. -/
def measurementCircle (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ = R}

/-- Definitional expansion of `measurementCircle`. -/
theorem measurementCircle_def (R : ℝ) :
    measurementCircle R = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = R} := by rfl

/-- Membership characterization for `measurementCircle R`. -/
@[simp, grind =]
theorem mem_measurementCircle_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ measurementCircle R ↔ ‖x‖ = R := by rfl

/-- Open disk `B_R = {x ∈ ℝ² | ‖x‖ < R}` centered at the origin. -/
noncomputable def openDisk (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 R

/-- Definitional expansion of `openDisk`. -/
theorem openDisk_def (R : ℝ) : openDisk R = Metric.ball 0 R := by rfl

/-- Membership characterization for `openDisk R`. -/
@[simp, grind =]
theorem mem_openDisk_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openDisk R ↔ ‖x‖ < R := by
  simp [openDisk]

/-- Points on `Γ_R` lie strictly outside `closure D` whenever `closure D ⊆ B_R`, and hence have
strictly positive distance to every source point `y ∈ D`. -/
theorem measurementCircle_disjoint_of_closure_subset {R : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : closure D ⊆ openDisk R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ measurementCircle R) :
    x ∉ closure D ∧ ∀ y ∈ D, 0 < dist x y := by
  have hx_not_cl : x ∉ closure D := by
    intro hxcl
    have hlt : ‖x‖ < R := mem_openDisk_iff.mp (hD hxcl)
    rw [mem_measurementCircle_iff.mp hx] at hlt
    exact lt_irrefl R hlt
  refine ⟨hx_not_cl, fun y hy ↦ dist_pos.mpr fun hxy ↦ ?_⟩
  subst hxy
  exact hx_not_cl (subset_closure hy)

/-- Every point `x ∈ Γ_R` is distinct from every `y ∈ closure D` when `closure D ⊆ B_R`. -/
theorem ne_of_mem_measurementCircle_of_mem_closure {R : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : closure D ⊆ openDisk R)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ measurementCircle R) (hy : y ∈ closure D) :
    x ≠ y := by
  rintro rfl
  exact (measurementCircle_disjoint_of_closure_subset hD hx).1 hy

/-! ### 2. Deterministic Forward Helmholtz Equation and Sommerfeld Radiation Condition -/

/-- Pointwise `C²` solution predicate for the two-dimensional inhomogeneous Helmholtz equation
`Δu(x) + κ² (1 + η(x)) u(x) = f(x)` on `U ⊆ ℝ²`. -/
def SatisfiesDeterministicHelmholtz (κ : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ContDiffOn ℝ 2 u U ∧
    ∀ x ∈ U, Elasticity.planarScalarLaplacian u x +
      (κ ^ 2 : ℂ) * (1 + (η x : ℂ)) * u x = f x

/-- Definitional expansion of `SatisfiesDeterministicHelmholtz`. -/
theorem satisfiesDeterministicHelmholtz_def (κ : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesDeterministicHelmholtz κ η f u U =
      (ContDiffOn ℝ 2 u U ∧
        ∀ x ∈ U, Elasticity.planarScalarLaplacian u x +
          (κ ^ 2 : ℂ) * (1 + (η x : ℂ)) * u x = f x) := by rfl

/-- Equivalence characterization of `SatisfiesDeterministicHelmholtz`. -/
@[simp, grind =]
theorem satisfiesDeterministicHelmholtz_iff {κ : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f u : EuclideanSpace ℝ (Fin 2) → ℂ} {U : Set (EuclideanSpace ℝ (Fin 2))} :
    SatisfiesDeterministicHelmholtz κ η f u U ↔
      ContDiffOn ℝ 2 u U ∧
        ∀ x ∈ U, Elasticity.planarScalarLaplacian u x +
          (κ ^ 2 : ℂ) * (1 + (η x : ℂ)) * u x = f x := by rfl

/-- Two-dimensional outgoing Sommerfeld radiation condition
`lim_{‖x‖ → ∞} √‖x‖ ‖∂_r u(x) - i κ u(x)‖ = 0`. -/
def SatisfiesSommerfeldRadiation (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (κ : ℂ) * u x‖)
    (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

/-- Definitional expansion of `SatisfiesSommerfeldRadiation`. -/
theorem satisfiesSommerfeldRadiation_def (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    SatisfiesSommerfeldRadiation κ u =
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (κ : ℂ) * u x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by rfl

/-- Equivalence characterization of `SatisfiesSommerfeldRadiation`. -/
@[simp, grind =]
theorem satisfiesSommerfeldRadiation_iff {κ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ} :
    SatisfiesSommerfeldRadiation κ u ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (κ : ℂ) * u x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by rfl

/-- Complex-limit formulation of `SatisfiesSommerfeldRadiation`:
`lim_{‖x‖ → ∞} √‖x‖ (∂_r u(x) - i κ u(x)) = 0` in `ℂ`. -/
theorem satisfiesSommerfeldRadiation_iff_tendsto_complex
    {κ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ} :
    SatisfiesSommerfeldRadiation κ u ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt ‖x‖ : ℂ) * (Elasticity.radialDerivScalar u x - Complex.I * (κ : ℂ) * u x))
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hnorm : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (κ : ℂ) * u x‖) =
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖(Real.sqrt ‖x‖ : ℂ) * (Elasticity.radialDerivScalar u x - Complex.I * (κ : ℂ) * u x)‖) := by
    ext x
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg ‖x‖)]
  rw [satisfiesSommerfeldRadiation_iff, hnorm, ← tendsto_zero_iff_norm_tendsto_zero]

/-- In a homogeneous medium (`η = 0`) with zero source (`f = 0`) on all of `ℝ²`, the only entire
Sommerfeld-radiating `C²` solution for `κ > 0` is `u = 0`. -/
theorem eq_zero_of_homogeneous_helmholtz_of_sommerfeld {κ : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hκ : 0 < κ)
    (hhelm : SatisfiesDeterministicHelmholtz κ 0 0 u univ)
    (hrad : SatisfiesSommerfeldRadiation κ u) :
    ∀ x, u x = 0 := by
  rw [satisfiesDeterministicHelmholtz_iff] at hhelm
  rw [satisfiesSommerfeldRadiation_iff] at hrad
  refine Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld hκ
    (contDiffOn_univ.mp hhelm.1) (fun x ↦ ?_) hrad
  simpa using hhelm.2 x (mem_univ x)

/-! ### 3. Three Inverse Random Source Regimes and the Two-Stage Reconstruction Map -/

/-- Classification of the three inverse random source problems according to the medium relative
permittivity `η`. -/
inductive InverseProblemKind : Type
  | ip1Homogeneous
  | ip2KnownInhomogeneous
  | ip3UnknownInhomogeneous
  deriving DecidableEq, Repr

/-- Compatibility between an `InverseProblemKind`, the medium relative permittivity `η`, and the
measurement radius `R > 0`:
- `ip1Homogeneous`: homogeneous medium `η = 0`;
- `ip2KnownInhomogeneous` and `ip3UnknownInhomogeneous`: `η` is supported inside the open disk
  `B_R` (`HasCompactSupport η` with `tsupport η ⊆ openDisk R`). -/
def InverseProblemMatchesEta (kind : InverseProblemKind) (R : ℝ)
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  match kind with
  | .ip1Homogeneous => η = 0
  | .ip2KnownInhomogeneous => HasCompactSupport η ∧ tsupport η ⊆ openDisk R
  | .ip3UnknownInhomogeneous => HasCompactSupport η ∧ tsupport η ⊆ openDisk R

/-- Definitional expansion of `InverseProblemMatchesEta`. -/
theorem inverseProblemMatchesEta_def (kind : InverseProblemKind) (R : ℝ)
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InverseProblemMatchesEta kind R η =
      match kind with
      | .ip1Homogeneous => η = 0
      | .ip2KnownInhomogeneous => HasCompactSupport η ∧ tsupport η ⊆ openDisk R
      | .ip3UnknownInhomogeneous => HasCompactSupport η ∧ tsupport η ⊆ openDisk R := by rfl

/-- Characterization of `InverseProblemMatchesEta` in the homogeneous case (`IP1`). -/
@[simp, grind =]
theorem inverseProblemMatchesEta_ip1_iff {R : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} :
    InverseProblemMatchesEta .ip1Homogeneous R η ↔ η = 0 := by rfl

/-- Characterization of `InverseProblemMatchesEta` in the known inhomogeneous case (`IP2`). -/
@[simp, grind =]
theorem inverseProblemMatchesEta_ip2_iff {R : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} :
    InverseProblemMatchesEta .ip2KnownInhomogeneous R η ↔
      HasCompactSupport η ∧ tsupport η ⊆ openDisk R := by rfl

/-- Characterization of `InverseProblemMatchesEta` in the unknown inhomogeneous case (`IP3`). -/
@[simp, grind =]
theorem inverseProblemMatchesEta_ip3_iff {R : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} :
    InverseProblemMatchesEta .ip3UnknownInhomogeneous R η ↔
      HasCompactSupport η ∧ tsupport η ⊆ openDisk R := by rfl

/-- Every homogeneous medium `η = 0` also satisfies the support condition of `IP2` and `IP3`. -/
theorem inverseProblemMatchesEta_zero (kind : InverseProblemKind) (R : ℝ) :
    InverseProblemMatchesEta kind R 0 := by
  cases kind <;> simp [HasCompactSupport.zero, tsupport_eq_empty_iff.mpr rfl]

/-- Abstract two-stage reconstruction operator: Stage 1 maps multi-frequency boundary measurement
data `p : P` to an initial homogeneous-medium Kaczmarz reconstruction `X = stageOne p`, and
Stage 2 maps `X` to the enhanced statistical profile `χ(X) = stageTwo (stageOne p)` trained on
paired dataset samples `{(stageOne p_i, Y_i)}`. -/
def TwoStageReconstructionMap {P X Y : Type*} (stageOne : P → X) (stageTwo : X → Y) (p : P) : Y :=
  stageTwo (stageOne p)

/-- Definitional expansion of `TwoStageReconstructionMap`. -/
theorem twoStageReconstructionMap_def {P X Y : Type*} (stageOne : P → X) (stageTwo : X → Y) :
    TwoStageReconstructionMap stageOne stageTwo = fun p ↦ stageTwo (stageOne p) := by rfl

/-- Pointwise evaluation of `TwoStageReconstructionMap`. -/
@[simp, grind =]
theorem twoStageReconstructionMap_apply {P X Y : Type*} (stageOne : P → X) (stageTwo : X → Y)
    (p : P) : TwoStageReconstructionMap stageOne stageTwo p = stageTwo (stageOne p) := by rfl

/-- Medium-independence of the two-stage training and testing pipeline: given two synthetic
datasets `trainData₁` and `trainData₂` whose observed multi-frequency boundary measurements and
target statistics coincide (`trainData₁ = trainData₂`), and two test measurements
`pTest₁ = pTest₂` on `Γ_R`, the trained Stage-2 predictor and final reconstruction coincide
identically regardless of the underlying medium permittivities `η₁` and `η₂` across `IP1`, `IP2`,
and `IP3`. -/
theorem twoStageReconstruction_eta_independent {P X Y : Type*} {M : ℕ}
    (stageOne : P → X) (trainer : (Fin M → X × Y) → (X → Y))
    {trainData₁ trainData₂ : Fin M → P × Y} (hData : trainData₁ = trainData₂)
    {pTest₁ pTest₂ : P} (hpTest : pTest₁ = pTest₂) :
    TwoStageReconstructionMap stageOne
        (trainer (fun i ↦ (stageOne (trainData₁ i).1, (trainData₁ i).2))) pTest₁ =
      TwoStageReconstructionMap stageOne
        (trainer (fun i ↦ (stageOne (trainData₂ i).1, (trainData₂ i).2))) pTest₂ := by
  rw [hData, hpTest]

/-! ### 4. Two-Dimensional Helmholtz Green's Function and Pointwise PDE -/

/-- Outgoing Green's function `G(x, y, κ) = -(i / 4) H_0^{(1)}(κ ‖x - y‖)` of the two-dimensional
Helmholtz equation `Δ_x G + κ² G = δ(x - y)` (with sign convention `Δ G + κ² G = δ` matching
`Δ u + κ² u = f`). -/
noncomputable def helmholtzGreen2D (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(Complex.I / 4) * Complex.hankelH1Int 0 (κ * ‖x - y‖)

/-- Definitional expansion of `helmholtzGreen2D`. -/
theorem helmholtzGreen2D_def (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D κ x y = -(Complex.I / 4) * Complex.hankelH1Int 0 (κ * ‖x - y‖) := by rfl

/-- Real part `Re G(x, y, κ) = (1 / 4) Y_0(κ ‖x - y‖)` of the 2D Helmholtz Green's function. -/
@[simp, grind =]
theorem re_helmholtzGreen2D (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    (helmholtzGreen2D κ x y).re = (1 / 4 : ℝ) * Real.besselYInt 0 (κ * ‖x - y‖) := by
  rw [helmholtzGreen2D_def, Complex.hankelH1Int_def]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Imaginary part `Im G(x, y, κ) = -(1 / 4) J_0(κ ‖x - y‖)` of the 2D Helmholtz Green's
function. -/
@[simp, grind =]
theorem im_helmholtzGreen2D (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    (helmholtzGreen2D κ x y).im = -(1 / 4 : ℝ) * Real.besselJ (0 : ℤ) (κ * ‖x - y‖) := by
  rw [helmholtzGreen2D_def, Complex.hankelH1Int_def]
  simp only [neg_mul, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Symmetry `G(x, y, κ) = G(y, x, κ)` of the 2D Helmholtz Green's function. -/
theorem helmholtzGreen2D_symm (κ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D κ x y = helmholtzGreen2D κ y x := by
  rw [helmholtzGreen2D_def, helmholtzGreen2D_def, norm_sub_rev]

/-- Translation invariance `G(x + a, y + a, κ) = G(x, y, κ)`. -/
@[simp]
theorem helmholtzGreen2D_add_right (κ : ℝ) (x y a : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D κ (x + a) (y + a) = helmholtzGreen2D κ x y := by
  rw [helmholtzGreen2D_def, helmholtzGreen2D_def, add_sub_add_right_eq_sub]

/-- Link to the unit-wavenumber tempered fundamental solution
`TemperedDistribution.helmholtzFundSol2D` (`(-Δ - 1) Φ₂ = δ₀`): for `κ > 0`,
`helmholtzGreen2D κ x y = -Φ₂(κ • (x - y))`. -/
theorem helmholtzGreen2D_eq_neg_helmholtzFundSol2D {κ : ℝ} (hκ : 0 < κ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGreen2D κ x y = -TemperedDistribution.helmholtzFundSol2D (κ • (x - y)) := by
  rw [helmholtzGreen2D_def, TemperedDistribution.helmholtzFundSol2D_def, norm_smul,
    Real.norm_of_nonneg hκ.le, neg_mul]

/-- Joint continuity of `(x, y) ↦ helmholtzGreen2D κ x y` off the diagonal `{p | p.1 ≠ p.2}` for
`0 < κ`. -/
theorem continuousOn_helmholtzGreen2D_offDiag {κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        helmholtzGreen2D κ p.1 p.2)
      {p | p.1 ≠ p.2} := by
  intro p hp
  have hpos : 0 < κ * ‖p.1 - p.2‖ :=
    mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ κ * ‖q.1 - q.2‖
  have harg : ContinuousAt g p :=
    continuousAt_const.mul ((continuous_fst.sub continuous_snd).norm.continuousAt)
  have hhank : ContinuousAt (Complex.hankelH1Int 0) (g p) :=
    (Complex.contDiffAt_hankelH1Int 0 hpos).continuousAt
  have hcomp : ContinuousAt (fun q ↦ Complex.hankelH1Int 0 (g q)) p := hhank.comp harg
  exact (continuousAt_const.mul hcomp).continuousWithinAt

/-- Continuity of `z ↦ helmholtzGreen2D κ z y` on `{z | z ≠ y}` for `0 < κ`. -/
theorem continuousOn_helmholtzGreen2D {κ : ℝ} (hκ : 0 < κ) (y : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun z ↦ helmholtzGreen2D κ z y) {z | z ≠ y} := by
  intro z hz
  have hpos : 0 < κ * ‖z - y‖ := mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ κ * ‖w - y‖
  have harg : ContinuousAt g z :=
    continuousAt_const.mul ((continuous_id.sub continuous_const).norm.continuousAt)
  have hhank : ContinuousAt (Complex.hankelH1Int 0) (g z) :=
    (Complex.contDiffAt_hankelH1Int 0 hpos).continuousAt
  have hcomp : ContinuousAt (fun w ↦ Complex.hankelH1Int 0 (g w)) z := hhank.comp harg
  exact (continuousAt_const.mul hcomp).continuousWithinAt

/-- Continuity of `y ↦ helmholtzGreen2D κ x y` on `{y | y ≠ x}` for `0 < κ`. -/
theorem continuousOn_helmholtzGreen2D_right {κ : ℝ} (hκ : 0 < κ) (x : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun y ↦ helmholtzGreen2D κ x y) {y | y ≠ x} := by
  have heq : (fun y ↦ helmholtzGreen2D κ x y) = fun y ↦ helmholtzGreen2D κ y x :=
    funext fun y ↦ helmholtzGreen2D_symm κ x y
  rw [heq]
  exact continuousOn_helmholtzGreen2D hκ x

private lemma planarPartial_comp_sub_right (j : Fin 2) (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (y x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (fun z ↦ v (z - y)) x = Elasticity.planarPartial j v (x - y) := by
  rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, fderiv_comp_sub]

private lemma planarScalarLaplacian_comp_sub_right (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (y x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun z ↦ v (z - y)) x =
      Elasticity.planarScalarLaplacian v (x - y) := by
  rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]
  have h0 : Elasticity.planarPartial 0 (fun z ↦ v (z - y)) =
      fun w ↦ Elasticity.planarPartial 0 v (w - y) :=
    funext fun w ↦ planarPartial_comp_sub_right 0 v y w
  have h1 : Elasticity.planarPartial 1 (fun z ↦ v (z - y)) =
      fun w ↦ Elasticity.planarPartial 1 v (w - y) :=
    funext fun w ↦ planarPartial_comp_sub_right 1 v y w
  rw [h0, h1, planarPartial_comp_sub_right, planarPartial_comp_sub_right]

/-- Pointwise `C²` regularity and homogeneous Helmholtz PDE `(Δ_x + κ²) G(x, y, κ) = 0` for
`0 < κ` and `x ≠ y`. -/
theorem helmholtzGreen2D_pde {κ : ℝ} (hκ : 0 < κ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) :
    ContDiffAt ℝ 2 (fun z ↦ helmholtzGreen2D κ z y) x ∧
      Elasticity.planarScalarLaplacian (fun z ↦ helmholtzGreen2D κ z y) x +
        (κ ^ 2 : ℂ) * helmholtzGreen2D κ x y = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun w ↦ -(Complex.I / 4) * Complex.hankelH1Int 0 (κ * ‖w‖)
  have hv_cd : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ≠ 0 → ContDiffAt ℝ 2 v w := by
    intro w hw
    have hkw : 0 < κ * ‖w‖ := mul_pos hκ (norm_pos_iff.mpr hw)
    let g_norm : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ κ * ‖u‖
    have hnorm : ContDiffAt ℝ 2 g_norm w :=
      contDiffAt_const.mul (contDiffAt_norm ℝ hw)
    have hh : ContDiffAt ℝ 2 (Complex.hankelH1Int 0) (g_norm w) :=
      (Complex.contDiffAt_hankelH1Int 0 hkw).of_le (by simp)
    exact contDiffAt_const.mul (hh.comp w hnorm)
  have hw0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  let g_sub : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z - y
  have hsub_cd : ContDiffAt ℝ 2 g_sub x := contDiffAt_id.sub contDiffAt_const
  have hcd_x : ContDiffAt ℝ 2 (fun z ↦ helmholtzGreen2D κ z y) x := by
    change ContDiffAt ℝ 2 (v ∘ g_sub) x
    exact (hv_cd hw0).comp x hsub_cd
  refine ⟨hcd_x, ?_⟩
  let w := x - y
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  obtain ⟨θ, hθ⟩ := Elasticity.exists_polarPt w
  let r := ‖w‖
  have hpol_w : Elasticity.polarPt r θ = w := hθ
  have hpol_cd : ContDiffAt ℝ 2 v (Elasticity.polarPt r θ) := by
    rw [hpol_w]; exact hv_cd hw0
  have hpol_lap := Elasticity.polar_laplacian_eq hpol_cd
  have hrad_eq : ∀ᶠ ρ in 𝓝 r, ∀ φ : ℝ,
      v (Elasticity.polarPt ρ φ) = -(Complex.I / 4) * Complex.hankelH1Int 0 (κ * ρ) := by
    filter_upwards [eventually_gt_nhds hr_pos] with ρ hρ φ
    dsimp only [v]
    rw [Elasticity.norm_polarPt hρ.le φ]
  have hdθ_zero : deriv (fun φ ↦ deriv (fun φ' ↦ v (Elasticity.polarPt r φ')) φ) θ = 0 := by
    have hconst1 : ∀ φ, deriv (fun φ' ↦ v (Elasticity.polarPt r φ')) φ = 0 := fun φ ↦ by
      have heq : (fun φ' ↦ v (Elasticity.polarPt r φ')) =
          fun _ ↦ -(Complex.I / 4) * Complex.hankelH1Int 0 (κ * r) := by
        ext φ'; dsimp only [v]; rw [Elasticity.norm_polarPt hr_pos.le φ']
      rw [heq, deriv_const]
    rw [funext hconst1, deriv_const]
  let f_rad : ℝ → ℂ := fun ρ ↦ -(Complex.I / 4) * Complex.hankelH1Int 0 (κ * ρ)
  have hf_ev : (fun ρ ↦ v (Elasticity.polarPt ρ θ)) =ᶠ[𝓝 r] f_rad :=
    hrad_eq.mono fun ρ hρ ↦ hρ θ
  have hf_ev2 : (fun ρ ↦ deriv (fun ρ' ↦ v (Elasticity.polarPt ρ' θ)) ρ) =ᶠ[𝓝 r] deriv f_rad := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf_ev
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun ρ hρ ↦ EventuallyEq.deriv_eq ?_⟩
    exact Metric.eventually_nhds_iff.mpr ⟨ε - dist ρ r, sub_pos.mpr hρ, fun ρ' hρ' ↦
      hball (lt_of_le_of_lt (dist_triangle ρ' ρ r) (by linarith))⟩
  have hkr : 0 < κ * r := mul_pos hκ hr_pos
  have hdH2 : HasDerivAt (deriv (Complex.hankelH1Int 0))
      (deriv (deriv (Complex.hankelH1Int 0)) (κ * r)) (κ * r) :=
    (((Complex.contDiffAt_hankelH1Int 0 hkr).derivWithin (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasDerivAt
  have hdf1_at : ∀ {ρ : ℝ}, 0 < ρ → HasDerivAt f_rad
      (-(Complex.I / 4) * ((κ : ℂ) * deriv (Complex.hankelH1Int 0) (κ * ρ))) ρ := by
    intro ρ hρ
    have hkρ : 0 < κ * ρ := mul_pos hκ hρ
    have hd1 := ((Complex.contDiffAt_hankelH1Int 0 hkρ).differentiableAt (by simp)).hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul κ
    exact ((hd1.scomp ρ hmul).const_mul (-(Complex.I / 4))).congr_deriv
      (by simp [Complex.real_smul])
  have hdf1 : deriv f_rad r =
      -(Complex.I / 4) * ((κ : ℂ) * deriv (Complex.hankelH1Int 0) (κ * r)) :=
    (hdf1_at hr_pos).deriv
  have hdf2 : deriv (deriv f_rad) r =
      -(Complex.I / 4) * ((κ : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) (κ * r)) := by
    have hev_d : deriv f_rad =ᶠ[𝓝 r]
        fun ρ ↦ -(Complex.I / 4) * ((κ : ℂ) * deriv (Complex.hankelH1Int 0) (κ * ρ)) := by
      filter_upwards [eventually_gt_nhds hr_pos] with ρ hρ using (hdf1_at hρ).deriv
    rw [hev_d.deriv_eq]
    have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ r := by
      simpa using (hasDerivAt_id' r).const_mul κ
    have hd2 : HasDerivAt
        (fun ρ ↦ -(Complex.I / 4) * ((κ : ℂ) * deriv (Complex.hankelH1Int 0) (κ * ρ)))
        (-(Complex.I / 4) * ((κ : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) (κ * r))) r := by
      refine (((hdH2.scomp r hmul).const_mul (κ : ℂ)).const_mul (-(Complex.I / 4))).congr_deriv ?_
      simp [Complex.real_smul]
      ring
    exact hd2.deriv
  rw [hf_ev2.deriv_eq, hf_ev.deriv_eq, hdθ_zero, add_zero, hdf2, hdf1, hpol_w] at hpol_lap
  have hbessel := Complex.sq_mul_deriv_deriv_hankelH1Int_add 0 hkr
  simp only [Int.cast_zero, zero_pow two_ne_zero, sub_zero] at hbessel
  have hlap_G : Elasticity.planarScalarLaplacian (fun z ↦ helmholtzGreen2D κ z y) x =
      Elasticity.planarScalarLaplacian v w :=
    planarScalarLaplacian_comp_sub_right v y x
  rw [hlap_G, show helmholtzGreen2D κ x y = v w from by rfl]
  have hr_ne : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  apply mul_left_cancel₀ hr_ne
  rw [mul_zero, mul_add]
  have hcast : ((κ * r : ℝ) : ℂ) = (κ : ℂ) * (r : ℂ) := by push_cast; rfl
  rw [hcast] at hbessel
  dsimp only [v]
  linear_combination -hpol_lap - (Complex.I / 4) * hbessel

/-- Far-field Sonin–Pólya decay of `helmholtzGreen2D`: for `κ > 0`, there exists `C > 0` such that
`‖G(x, y, κ)‖ ≤ C * ‖x - y‖ ^ (-1 / 2)` whenever `1 ≤ κ * ‖x - y‖`. -/
theorem exists_norm_helmholtzGreen2D_le_rpow_neg_half {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin 2), 1 ≤ κ * ‖x - y‖ →
      ‖helmholtzGreen2D κ x y‖ ≤ C * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := TemperedDistribution.exists_norm_helmholtzFundSol2D_le_rpow_neg_half
  refine ⟨C₀ * κ ^ (-(1 / 2 : ℝ)), mul_pos hC₀ (Real.rpow_pos_of_pos hκ _), fun x y hxy ↦ ?_⟩
  rw [helmholtzGreen2D_eq_neg_helmholtzFundSol2D hκ, norm_neg]
  have hsmul : 1 ≤ ‖κ • (x - y)‖ := by
    rwa [norm_smul, Real.norm_of_nonneg hκ.le]
  have h1 := hbd (κ • (x - y)) hsmul
  rw [norm_smul, Real.norm_of_nonneg hκ.le,
    Real.mul_rpow hκ.le (norm_nonneg (x - y))] at h1
  linarith

/-! ### 5. Infinite-Dimensional Spatial White Noise (`IsIsonormalProcess`) -/

/-- Kolmogorov realization of an **isonormal Gaussian process** over an arbitrary (possibly
infinite-dimensional) real inner product space `H`: choosing a vector-space Hamel basis
`b = Module.Basis.ofVectorSpace ℝ H` and equipping `Ω = ofVectorSpaceIndex ℝ H → ℝ` with the
centered Gaussian projective limit measure whose covariance kernel is `K i j = ⟪b i, b j⟫_ℝ`,
the finite coordinate-pairing map `h ↦ fun ω ↦ ∑ i ∈ (b.repr h).support, (b.repr h) i * ω i`
is linear and satisfies `ProbabilityTheory.IsIsonormalProcess`. -/
theorem exists_isIsonormalProcess_innerSpace.{u} (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : H →ₗ[ℝ] (Ω → ℝ)),
      IsIsonormalProcess W P := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex ℝ H
  let b : Module.Basis ι ℝ H := Module.Basis.ofVectorSpace ℝ H
  let K : ι → ι → ℝ := fun i j ↦ ⟪b i, b j⟫_ℝ
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner b
  let P : Measure (ι → ℝ) := gaussianProcessLaw 0 K hK
  let W : H →ₗ[ℝ] ((ι → ℝ) → ℝ) :=
    { toFun := fun h ω ↦ (b.repr h).sum fun i c ↦ c * ω i
      map_add' := fun h₁ h₂ ↦ by
        ext ω
        simp only [map_add, Pi.add_apply]
        exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      map_smul' := fun r h ↦ by
        ext ω
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc] }
  refine ⟨ι → ℝ, inferInstance, P, W, ⟨inferInstance, fun h ↦ ?_⟩⟩
  let I : Finset ι := (b.repr h).support
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : I, ((b.repr h) i.1) • ContinuousLinearMap.proj i
  have hW_eq : W h = L ∘ I.restrict := by
    ext ω
    change ∑ i ∈ I, (b.repr h) i * ω i = (∑ i : I, ((b.repr h) i.1) • ContinuousLinearMap.proj i)
      (I.restrict ω)
    rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.restrict_def]
  have hmeas : Measurable (W h) := by
    rw [hW_eq]
    exact L.continuous.measurable.comp (Finset.measurable_restrict I)
  refine ⟨hmeas, ⟨hmeas.aemeasurable, ?_⟩⟩
  have hgP := isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hgauss_I : HasGaussianLaw I.restrict P := hgP.hasGaussianLaw I
  have hgauss_Wh : HasGaussianLaw (W h) P := by
    rw [hW_eq]; exact hgauss_I.map L
  have hmean : ∫ ω, W h ω ∂P = 0 := by
    change ∫ ω, ∑ i ∈ I, (b.repr h) i * ω i ∂P = 0
    rw [integral_finsetSum _ fun i _ ↦
      ((hgP.hasGaussianLaw_eval i).integrable).const_mul ((b.repr h) i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_eval_gaussianProcessLaw, Pi.zero_apply, mul_zero]
  have hvar : Var[W h; P] = ‖h‖ ^ 2 := by
    have hsum_fn : W h = ∑ i ∈ I, fun ω : ι → ℝ ↦ (b.repr h) i * ω i := by
      ext ω; simp [W, I, Finsupp.sum]
    have hmem : ∀ i ∈ I, MemLp (fun ω : ι → ℝ ↦ (b.repr h) i * ω i) 2 P :=
      fun i _ ↦ (hgP.hasGaussianLaw_eval i).memLp_two.const_mul ((b.repr h) i)
    rw [hsum_fn, variance_sum' hmem]
    have hcov_step : ∀ i ∈ I, ∀ j ∈ I,
        cov[fun ω : ι → ℝ ↦ (b.repr h) i * ω i, fun ω : ι → ℝ ↦ (b.repr h) j * ω j; P] =
          (b.repr h) i * (b.repr h) j * ⟪b i, b j⟫_ℝ := fun i _ j _ ↦ by
      change cov[((b.repr h) i) • fun ω : ι → ℝ ↦ ω i,
        ((b.repr h) j) • fun ω : ι → ℝ ↦ ω j; P] = _
      rw [covariance_smul_left, covariance_smul_right,
        covariance_eval_gaussianProcessLaw 0 K hK i j]
      dsimp only [K]; ring
    have hbh : ∑ i ∈ I, (b.repr h) i • b i = h := by
      simpa [I, Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr h
    calc ∑ i ∈ I, ∑ j ∈ I,
          cov[fun ω : ι → ℝ ↦ (b.repr h) i * ω i, fun ω : ι → ℝ ↦ (b.repr h) j * ω j; P]
        = ∑ i ∈ I, ∑ j ∈ I, (b.repr h) i * (b.repr h) j * ⟪b i, b j⟫_ℝ :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hcov_step i hi j hj
      _ = ⟪∑ i ∈ I, (b.repr h) i • b i, ∑ j ∈ I, (b.repr h) j • b j⟫_ℝ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left, real_inner_smul_right]; ring
      _ = ⟪h, h⟫_ℝ := by rw [hbh]
      _ = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
  rw [hgauss_Wh.map_eq_gaussianReal, hmean, hvar]
  congr 2
  apply NNReal.coe_injective
  simp

/-- Existence of spatial white noise on any domain `D ⊆ ℝ²`, realized as an isonormal Gaussian
process `W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)` on a probability space `(Ω, P)`. -/
theorem spatialWhiteNoise_exists (D : Set (EuclideanSpace ℝ (Fin 2))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)),
      IsIsonormalProcess W P :=
  exists_isIsonormalProcess_innerSpace (Lp ℝ 2 (volume.restrict D))

/-! ### 6. Mild Solution of the Stochastic Helmholtz Equation and Mean / Variance Equations -/

section MildSolution

/-- Uniform bound on `y ↦ helmholtzGreen2D κ x y` over a bounded domain `D` when `x ∉ closure D`
and `0 < κ`. -/
lemma exists_bound_helmholtzGreen2D_on_domain {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_bdd : Bornology.IsBounded D) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ M ≥ 0, ∀ y ∈ D, ‖helmholtzGreen2D κ x y‖ ≤ M := by
  have hK : IsCompact (closure D) := hD_bdd.isCompact_closure
  have hcont : ContinuousOn (fun y ↦ helmholtzGreen2D κ x y) (closure D) :=
    (continuousOn_helmholtzGreen2D_right hκ x).mono fun y hy hxy ↦ hx (hxy ▸ hy)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right M 0, fun y hy ↦ ?_⟩
  exact (hM y (subset_closure hy)).trans (le_max_left M 0)

/-- Integrability of `y ↦ helmholtzGreen2D κ x y * (g y : ℂ)` on a bounded measurable domain `D`
for `x ∉ closure D`, `0 < κ`, and `g ∈ L²(D)`. -/
theorem integrableOn_helmholtzGreen2D_mul_mean {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 (volume.restrict D)) :
    IntegrableOn (fun y ↦ helmholtzGreen2D κ x y * (g y : ℂ)) D volume := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hg_int : Integrable g (volume.restrict D) := hg.integrable one_le_two
  obtain ⟨M, _, hM⟩ := exists_bound_helmholtzGreen2D_on_domain hD_bdd hx hκ
  have hG_cont : ContinuousOn (fun y ↦ helmholtzGreen2D κ x y) D :=
    (continuousOn_helmholtzGreen2D_right hκ x).mono fun y hy hxy ↦
      hx (hxy ▸ subset_closure hy)
  have hmeas : AEStronglyMeasurable (fun y ↦ helmholtzGreen2D κ x y * (g y : ℂ))
      (volume.restrict D) :=
    (hG_cont.aestronglyMeasurable hD_meas).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  refine (hg_int.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hD_meas] with y hy
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg (g y))

/-- Square-integrability of `y ↦ (helmholtzGreen2D κ x y).re * h y` on `D` when `D` is bounded and
measurable, `x ∉ closure D`, `0 < κ`, and `h ∈ L²(D)`. -/
theorem memLp_re_helmholtzGreen2D_mul {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    MemLp (fun y ↦ (helmholtzGreen2D κ x y).re * h y) 2 (volume.restrict D) := by
  obtain ⟨M, _, hM⟩ := exists_bound_helmholtzGreen2D_on_domain hD_bdd hx hκ
  have hG_cont : ContinuousOn (fun y ↦ (helmholtzGreen2D κ x y).re) D :=
    Complex.continuous_re.comp_continuousOn
      ((continuousOn_helmholtzGreen2D_right hκ x).mono fun y hy hxy ↦
        hx (hxy ▸ subset_closure hy))
  refine hh.of_le_mul (c := M)
    ((hG_cont.aestronglyMeasurable hD_meas).mul hh.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hD_meas] with y hy
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hM y hy)) (norm_nonneg _)

/-- Square-integrability of `y ↦ (helmholtzGreen2D κ x y).im * h y` on `D` when `D` is bounded and
measurable, `x ∉ closure D`, `0 < κ`, and `h ∈ L²(D)`. -/
theorem memLp_im_helmholtzGreen2D_mul {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    MemLp (fun y ↦ (helmholtzGreen2D κ x y).im * h y) 2 (volume.restrict D) := by
  obtain ⟨M, _, hM⟩ := exists_bound_helmholtzGreen2D_on_domain hD_bdd hx hκ
  have hG_cont : ContinuousOn (fun y ↦ (helmholtzGreen2D κ x y).im) D :=
    Complex.continuous_im.comp_continuousOn
      ((continuousOn_helmholtzGreen2D_right hκ x).mono fun y hy hxy ↦
        hx (hxy ▸ subset_closure hy))
  refine hh.of_le_mul (c := M)
    ((hG_cont.aestronglyMeasurable hD_meas).mul hh.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hD_meas] with y hy
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (hM y hy)) (norm_nonneg _)

/-- `L²(D)` test vector representing `y ↦ Re G(x, y, κ) * h(y)` for the stochastic Wiener integral
`∫_D Re G(x, y, κ) h(y) dW_y`. -/
noncomputable def stochGreenKernelRe {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    Lp ℝ 2 (volume.restrict D) :=
  (memLp_re_helmholtzGreen2D_mul hD_meas hD_bdd hx hκ hh).toLp
    (fun y ↦ (helmholtzGreen2D κ x y).re * h y)

/-- Definitional expansion of `stochGreenKernelRe`. -/
theorem stochGreenKernelRe_def {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    stochGreenKernelRe hD_meas hD_bdd hx hκ hh =
      (memLp_re_helmholtzGreen2D_mul hD_meas hD_bdd hx hκ hh).toLp
        (fun y ↦ (helmholtzGreen2D κ x y).re * h y) := by rfl

/-- `L²(D)` test vector representing `y ↦ Im G(x, y, κ) * h(y)` for the stochastic Wiener integral
`∫_D Im G(x, y, κ) h(y) dW_y`. -/
noncomputable def stochGreenKernelIm {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    Lp ℝ 2 (volume.restrict D) :=
  (memLp_im_helmholtzGreen2D_mul hD_meas hD_bdd hx hκ hh).toLp
    (fun y ↦ (helmholtzGreen2D κ x y).im * h y)

/-- Definitional expansion of `stochGreenKernelIm`. -/
theorem stochGreenKernelIm_def {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    stochGreenKernelIm hD_meas hD_bdd hx hκ hh =
      (memLp_im_helmholtzGreen2D_mul hD_meas hD_bdd hx hκ hh).toLp
        (fun y ↦ (helmholtzGreen2D κ x y).im * h y) := by rfl

/-- Squared `L²(D)` norm of `stochGreenKernelRe` equals `∫_{y ∈ D} |Re G(x, y, κ)|² h(y)² dy`. -/
theorem norm_sq_stochGreenKernelRe {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    ‖stochGreenKernelRe hD_meas hD_bdd hx hκ hh‖ ^ 2 =
      ∫ y in D, |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2 := by
  rw [stochGreenKernelRe, MemLp.norm_toLp_sq]
  refine setIntegral_congr_fun hD_meas fun y _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]

/-- Squared `L²(D)` norm of `stochGreenKernelIm` equals `∫_{y ∈ D} |Im G(x, y, κ)|² h(y)² dy`. -/
theorem norm_sq_stochGreenKernelIm {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) {κ : ℝ} (hκ : 0 < κ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D)) :
    ‖stochGreenKernelIm hD_meas hD_bdd hx hκ hh‖ ^ 2 =
      ∫ y in D, |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2 := by
  rw [stochGreenKernelIm, MemLp.norm_toLp_sq]
  refine setIntegral_congr_fun hD_meas fun y _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]

/-- Mild solution `u(x, κ, ω)` of the two-dimensional homogeneous stochastic Helmholtz equation
`Δu + κ² u = g + h Ẇ` evaluated at an exterior point `x ∉ closure D`:
`u(x, κ) = ∫_D G(x, y, κ) g(y) dy + ∫_D G(x, y, κ) h(y) dW_y`. -/
noncomputable def mildHelmholtzField {Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ))
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) (ω : Ω) : ℂ :=
  (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)) +
    (W (stochGreenKernelRe hD_meas hD_bdd hx hκ hh) ω : ℂ) +
    Complex.I * (W (stochGreenKernelIm hD_meas hD_bdd hx hκ hh) ω : ℂ)

/-- Definitional expansion of `mildHelmholtzField`. -/
theorem mildHelmholtzField_def {Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ))
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx = fun ω ↦
      (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)) +
        (W (stochGreenKernelRe hD_meas hD_bdd hx hκ hh) ω : ℂ) +
        Complex.I * (W (stochGreenKernelIm hD_meas hD_bdd hx hκ hh) ω : ℂ) := by rfl

/-- Pointwise evaluation of `mildHelmholtzField`. -/
@[simp, grind =]
theorem mildHelmholtzField_apply {Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ))
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) (ω : Ω) :
    mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω =
      (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)) +
        (W (stochGreenKernelRe hD_meas hD_bdd hx hκ hh) ω : ℂ) +
        Complex.I * (W (stochGreenKernelIm hD_meas hD_bdd hx hκ hh) ω : ℂ) := by rfl

/-- Real part of `mildHelmholtzField`. -/
@[grind =]
theorem re_mildHelmholtzField {Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ))
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) (ω : Ω) :
    (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re =
      (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)).re +
        W (stochGreenKernelRe hD_meas hD_bdd hx hκ hh) ω := by
  simp [mildHelmholtzField_apply]

/-- Imaginary part of `mildHelmholtzField`. -/
@[grind =]
theorem im_mildHelmholtzField {Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ))
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) (ω : Ω) :
    (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im =
      (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)).im +
        W (stochGreenKernelIm hD_meas hD_bdd hx hκ hh) ω := by
  simp [mildHelmholtzField_apply]

/-- Complex expectation identity `𝔼[u(x, κ)] = ∫_D G(x, y, κ) g(y) dy` for the mild solution. -/
theorem integral_mildHelmholtzField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    ∫ ω, mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω ∂P =
      ∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ) := by
  have := hW.isProbabilityMeasure
  let kRe := stochGreenKernelRe hD_meas hD_bdd hx hκ hh
  let kIm := stochGreenKernelIm hD_meas hD_bdd hx hκ hh
  let c : ℂ := ∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)
  have h1 : Integrable (fun _ : Ω ↦ c) P := integrable_const c
  have h2 : Integrable (fun ω : Ω ↦ (W kRe ω : ℂ)) P := (hW.integrable kRe).ofReal
  have h3 : Integrable (fun ω : Ω ↦ Complex.I * (W kIm ω : ℂ)) P :=
    (hW.integrable kIm).ofReal.const_mul Complex.I
  have h12 : Integrable (fun ω : Ω ↦ c + (W kRe ω : ℂ)) P := h1.add h2
  have heq : (fun ω ↦ mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω) =
      fun ω ↦ (c + (W kRe ω : ℂ)) + Complex.I * (W kIm ω : ℂ) :=
    funext fun ω ↦ mildHelmholtzField_apply hD_meas hD_bdd W hh hκ hx ω
  rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
    integral_complex_ofReal, hW.integral_eq_zero kRe, Complex.ofReal_zero, add_zero,
    integral_const_mul, integral_complex_ofReal, hW.integral_eq_zero kIm, Complex.ofReal_zero,
    mul_zero, add_zero]

/-- Real-part Fredholm integral equation of the first kind for the source mean `g`:
`𝔼[Re u(x, κ)] = ∫_{y ∈ D} Re G(x, y, κ) g(y) dy`. -/
theorem integral_re_mildHelmholtzField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 (volume.restrict D))
    (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    ∫ ω, (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re ∂P =
      ∫ y in D, (helmholtzGreen2D κ x y).re * g y := by
  have := hW.isProbabilityMeasure
  let kRe := stochGreenKernelRe hD_meas hD_bdd hx hκ hh
  let c : ℝ := (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)).re
  have heq : (fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re) =
      fun ω ↦ c + W kRe ω := funext fun ω ↦ re_mildHelmholtzField hD_meas hD_bdd W hh hκ hx ω
  rw [heq, integral_add (integrable_const c) (hW.integrable kRe), integral_const, probReal_univ,
    one_smul, hW.integral_eq_zero kRe, add_zero]
  dsimp only [c]
  have hint := integrableOn_helmholtzGreen2D_mul_mean hD_meas hD_bdd hx hκ hg
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  refine setIntegral_congr_fun hD_meas fun y _ ↦ ?_
  simp

/-- Imaginary-part Fredholm integral equation of the first kind for the source mean `g`:
`𝔼[Im u(x, κ)] = ∫_{y ∈ D} Im G(x, y, κ) g(y) dy`. -/
theorem integral_im_mildHelmholtzField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 (volume.restrict D))
    (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    ∫ ω, (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im ∂P =
      ∫ y in D, (helmholtzGreen2D κ x y).im * g y := by
  have := hW.isProbabilityMeasure
  let kIm := stochGreenKernelIm hD_meas hD_bdd hx hκ hh
  let c : ℝ := (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)).im
  have heq : (fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im) =
      fun ω ↦ c + W kIm ω := funext fun ω ↦ im_mildHelmholtzField hD_meas hD_bdd W hh hκ hx ω
  rw [heq, integral_add (integrable_const c) (hW.integrable kIm), integral_const, probReal_univ,
    one_smul, hW.integral_eq_zero kIm, add_zero]
  dsimp only [c]
  have hint := integrableOn_helmholtzGreen2D_mul_mean hD_meas hD_bdd hx hκ hg
  rw [← RCLike.im_eq_complex_im, ← integral_im hint]
  refine setIntegral_congr_fun hD_meas fun y _ ↦ ?_
  simp

/-- Real-part variance identity for the mild solution:
`𝕍[Re u(x, κ)] = ∫_{y ∈ D} |Re G(x, y, κ)|² h(y)² dy`. -/
theorem variance_re_mildHelmholtzField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re; P] =
      ∫ y in D, |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2 := by
  have := hW.isProbabilityMeasure
  let kRe := stochGreenKernelRe hD_meas hD_bdd hx hκ hh
  let c : ℝ := (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)).re
  have heq : (fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re) =
      fun ω ↦ c + W kRe ω := funext fun ω ↦ re_mildHelmholtzField hD_meas hD_bdd W hh hκ hx ω
  rw [heq, variance_const_add (hW.measurable kRe).aestronglyMeasurable c,
    hW.variance_eq_norm_sq kRe, norm_sq_stochGreenKernelRe]

/-- Imaginary-part variance identity for the mild solution:
`𝕍[Im u(x, κ)] = ∫_{y ∈ D} |Im G(x, y, κ)|² h(y)² dy`. -/
theorem variance_im_mildHelmholtzField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im; P] =
      ∫ y in D, |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2 := by
  have := hW.isProbabilityMeasure
  let kIm := stochGreenKernelIm hD_meas hD_bdd hx hκ hh
  let c : ℝ := (∫ y in D, helmholtzGreen2D κ x y * (g y : ℂ)).im
  have heq : (fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im) =
      fun ω ↦ c + W kIm ω := funext fun ω ↦ im_mildHelmholtzField hD_meas hD_bdd W hh hκ hx ω
  rw [heq, variance_const_add (hW.measurable kIm).aestronglyMeasurable c,
    hW.variance_eq_norm_sq kIm, norm_sq_stochGreenKernelIm]

/-- Difference-of-variances Fredholm integral equation of the first kind for reconstructing the
source variance `h²`:
`𝕍[Re u(x, κ)] - 𝕍[Im u(x, κ)] = ∫_{y ∈ D} (|Re G(x, y, κ)|² - |Im G(x, y, κ)|²) h(y)² dy`. -/
theorem variance_re_sub_im_mildHelmholtzField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : MemLp h 2 (volume.restrict D))
    {κ : ℝ} (hκ : 0 < κ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure D) :
    Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re; P] -
      Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im; P] =
      ∫ y in D, (|(helmholtzGreen2D κ x y).re| ^ 2 -
        |(helmholtzGreen2D κ x y).im| ^ 2) * (h y) ^ 2 := by
  rw [variance_re_mildHelmholtzField hD_meas hD_bdd hW hh hκ hx,
    variance_im_mildHelmholtzField hD_meas hD_bdd hW hh hκ hx]
  have h1 : IntegrableOn (fun y ↦ |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2) D volume := by
    refine (memLp_re_helmholtzGreen2D_mul hD_meas hD_bdd hx hκ hh).integrable_sq.congr ?_
    filter_upwards [ae_restrict_mem hD_meas] with y _
    rw [mul_pow, sq_abs]
  have h2 : IntegrableOn (fun y ↦ |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2) D volume := by
    refine (memLp_im_helmholtzGreen2D_mul hD_meas hD_bdd hx hκ hh).integrable_sq.congr ?_
    filter_upwards [ae_restrict_mem hD_meas] with y _
    rw [mul_pow, sq_abs]
  rw [← integral_sub h1 h2]
  refine setIntegral_congr_fun hD_meas fun y _ ↦ ?_
  ring

end MildSolution

/-! ### 7. Concrete Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness on `ℝ²` (`D = closedBall 0 1 ⊂ B_2`, sensor
`x = (2, 0) ∈ Γ_2`, wavenumber `κ = π / 2 > 0`, nonzero source profiles `g = 1` and `h = 1`):
all geometric, analytic, and stochastic hypotheses are simultaneously inhabited, `G(x, y, κ)`
solves the homogeneous Helmholtz PDE on `D`, and the total scattered field variance
`𝕍[Re u(x, κ)] + 𝕍[Im u(x, κ)]` is strictly positive. -/
theorem forwardModel_intended_domain_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let R : ℝ := 2
    let x : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk 2 0
    let κ : ℝ := π / 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    MeasurableSet D ∧
      Bornology.IsBounded D ∧
      closure D ⊆ openDisk R ∧
      x ∈ measurementCircle R ∧
      x ∉ closure D ∧
      0 < κ ∧
      MemLp g 2 (volume.restrict D) ∧
      MemLp h 2 (volume.restrict D) ∧
      (∀ y ∈ D, ContDiffAt ℝ 2 (fun z ↦ helmholtzGreen2D κ z y) x ∧
        Elasticity.planarScalarLaplacian (fun z ↦ helmholtzGreen2D κ z y) x +
          (κ ^ 2 : ℂ) * helmholtzGreen2D κ x y = 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (W : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] (Ω → ℝ)),
        IsIsonormalProcess W P ∧
          ∃ (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
            (hh : MemLp h 2 (volume.restrict D)) (hκ : 0 < κ) (hx : x ∉ closure D),
            0 < Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).re; P] +
              Var[fun ω ↦ (mildHelmholtzField hD_meas hD_bdd W (g := g) hh hκ hx ω).im; P] := by
  intro D R x κ g h
  have hD_meas : MeasurableSet D := measurableSet_closedBall
  have hD_bdd : Bornology.IsBounded D := isBounded_closedBall
  have hcl : closure D ⊆ openDisk R := by
    rw [isClosed_closedBall.closure_eq]
    intro y hy
    rw [mem_openDisk_iff]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hy) (by norm_num : (1 : ℝ) < 2)
  have hx_norm : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = (2 : ℝ) ^ 2 := by
      dsimp [x]; rw [Elasticity.norm_sq_planarRealVecMk]; ring
    nlinarith [norm_nonneg x]
  have hx_mem : x ∈ measurementCircle R := hx_norm
  have hdisj := measurementCircle_disjoint_of_closure_subset hcl hx_mem
  have hx_not_cl : x ∉ closure D := hdisj.1
  have hκ : 0 < κ := div_pos Real.pi_pos zero_lt_two
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hg : MemLp g 2 (volume.restrict D) := memLp_const 1
  have hh : MemLp h 2 (volume.restrict D) := memLp_const 1
  refine ⟨hD_meas, hD_bdd, hcl, hx_mem, hx_not_cl, hκ, hg, hh, fun y hy ↦ ?_, ?_⟩
  · exact helmholtzGreen2D_pde hκ (ne_of_mem_measurementCircle_of_mem_closure hcl hx_mem
      (subset_closure hy))
  · obtain ⟨Ω, mΩ, P, W, hW⟩ := spatialWhiteNoise_exists D
    refine ⟨Ω, mΩ, P, W, hW, ⟨hD_meas, hD_bdd, hh, hκ, hx_not_cl, ?_⟩⟩
    rw [variance_re_mildHelmholtzField hD_meas hD_bdd hW hh hκ hx_not_cl,
      variance_im_mildHelmholtzField hD_meas hD_bdd hW hh hκ hx_not_cl]
    have h1 : IntegrableOn (fun y ↦ |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2) D volume := by
      refine (memLp_re_helmholtzGreen2D_mul hD_meas hD_bdd hx_not_cl hκ hh).integrable_sq.congr ?_
      filter_upwards [ae_restrict_mem hD_meas] with y _
      rw [mul_pow, sq_abs]
    have h2 : IntegrableOn (fun y ↦ |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2) D volume := by
      refine (memLp_im_helmholtzGreen2D_mul hD_meas hD_bdd hx_not_cl hκ hh).integrable_sq.congr ?_
      filter_upwards [ae_restrict_mem hD_meas] with y _
      rw [mul_pow, sq_abs]
    rw [← integral_add h1 h2]
    have hsum_eq : ∫ y in D,
        (|(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2 +
          |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2) =
        ∫ y in D, ‖helmholtzGreen2D κ x y‖ ^ 2 := by
      refine setIntegral_congr_fun hD_meas fun y _ ↦ ?_
      dsimp [h]
      rw [one_pow, mul_one, mul_one, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsum_eq]
    have hint_norm : IntegrableOn (fun y ↦ ‖helmholtzGreen2D κ x y‖ ^ 2) D volume := by
      refine Integrable.congr (h1.add h2) ?_
      filter_upwards [ae_restrict_mem hD_meas] with y _
      change |(helmholtzGreen2D κ x y).re| ^ 2 * (h y) ^ 2 +
        |(helmholtzGreen2D κ x y).im| ^ 2 * (h y) ^ 2 = ‖helmholtzGreen2D κ x y‖ ^ 2
      dsimp [h]
      rw [one_pow, mul_one, mul_one, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ sq_nonneg ‖helmholtzGreen2D κ x y‖) hint_norm]
    have hsupp_sub : D ⊆ Function.support (fun y ↦ ‖helmholtzGreen2D κ x y‖ ^ 2) := by
      intro y hy
      rw [Function.mem_support]
      have hxy : x ≠ y :=
        ne_of_mem_measurementCircle_of_mem_closure hcl hx_mem (subset_closure hy)
      have hpos_arg : 0 < κ * ‖x - y‖ := mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      have hne0 : helmholtzGreen2D κ x y ≠ 0 := by
        rw [helmholtzGreen2D_def]
        exact mul_ne_zero (by simp [Complex.I_ne_zero]) (Complex.hankelH1Int_ne_zero 0 hpos_arg)
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne0)
    rw [inter_eq_self_of_subset_right hsupp_sub]
    exact measure_closedBall_pos volume 0 zero_lt_one

end Papers.arxiv_2303_16953
