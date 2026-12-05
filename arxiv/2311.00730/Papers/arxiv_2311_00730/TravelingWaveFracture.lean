module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Takeshi Takaishi, Yoshimi
   Tanaka, "What is the physical origin of the gradient flow structure of variational fracture
   models?", arXiv:2311.00730, https://arxiv.org/abs/2311.00730. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00730.PhaseFieldFracture

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral

/-!
# Traveling Wave Solutions of the Irreversible Fracture Phase Field Model on an Infinite Strip

Formalization of Subsection 4.2 of Kimura, Takaishi, and Tanaka
(`arXiv:2311.00730`):

1. **Infinite strip geometry and moving-frame operators**: strip domain `\Omega_H = \mathbb{R}`
   `\times (-H, H)` (`stripDomain`), upper and lower edges `\Gamma_H^\pm` (`stripBoundaryTop`,
   `stripBoundaryBottom`), coordinate partial derivatives (`partial1`, `partial2`), traveling-wave
   ansatz `travelingWaveProfile` (`\bar{f}(x_1 - V t, x_2)`), temporal derivative
   `hasDerivAt_travelingWaveProfile`, moving-frame invariance of spatial derivatives/strain/stress,
   and horizontal shift invariance (`travelingWaveProfile_shift_invariance`).
2. **Equivalence between time-dependent strip BVP and stationary traveling-wave system**:
   `travelingWave_strip_bvp_iff_stationary` proving equivalence of `\eqref{bvp}` on
   `\Omega_H \times \mathbb{R}` and `\eqref{tweq}` on `\Omega_H` under `0 < -V \partial_1 \bar{z}`.
3. **Traveling-wave energy increments, dissipation identity, and effective fracture energy**:
   regularized crack-length increment `waveCrackLengthIncrement` (`L_\varepsilon(t)`), regularized
   elastic-energy increment `waveElasticEnergyIncrement` (`E_\varepsilon(t)`), increment rates
   `hasDerivAt_waveCrackLengthIncrement` and `hasDerivAt_waveElasticEnergyIncrement`, the
   traveling-wave energy dissipation identity `hasDerivAt_waveTotalEnergyIncrement`
   (`\eqref{ediV}`), and the effective fracture energy identity `effectiveFractureEnergy_eq`
   (`\eqref{Gcep}`).
4. **Non-degenerate traveling-wave benchmark on `\Omega_1`**: smooth Gaussian–polynomial profile
   `stripBenchmarkPhase` and pure-shear displacement `stripBenchmarkDisp` verifying strict
   positivity of `\beta = \int_{\Omega_1} (\partial_1 \bar{z})^2 \, d\xi` and joint satisfiability
   of the moving-frame and boundary conditions (`stripBenchmark_moving_frame_joint`).

## Main declarations

- `Papers.arxiv_2311_00730.stripDomain`, `Papers.arxiv_2311_00730.stripBoundaryTop`,
  `Papers.arxiv_2311_00730.stripBoundaryBottom`, `Papers.arxiv_2311_00730.partial1`,
  `Papers.arxiv_2311_00730.partial2`, `Papers.arxiv_2311_00730.travelingWaveProfile`,
  `Papers.arxiv_2311_00730.hasDerivAt_travelingWaveProfile`,
  `Papers.arxiv_2311_00730.travelingWaveProfile_shift_invariance`,
  `Papers.arxiv_2311_00730.travelingWave_strip_bvp_iff_stationary`.
- `Papers.arxiv_2311_00730.waveCrackLengthIncrement`,
  `Papers.arxiv_2311_00730.waveElasticEnergyIncrement`,
  `Papers.arxiv_2311_00730.hasDerivAt_waveCrackLengthIncrement`,
  `Papers.arxiv_2311_00730.hasDerivAt_waveElasticEnergyIncrement`,
  `Papers.arxiv_2311_00730.hasDerivAt_waveTotalEnergyIncrement`,
  `Papers.arxiv_2311_00730.effectiveFractureEnergy`,
  `Papers.arxiv_2311_00730.effectiveFractureEnergy_eq`.
- `Papers.arxiv_2311_00730.stripBenchmarkPhase`, `Papers.arxiv_2311_00730.stripBenchmarkDisp`,
  `Papers.arxiv_2311_00730.stripBenchmark_kinetic_factor_pos`,
  `Papers.arxiv_2311_00730.stripBenchmark_moving_frame_joint`.

## Source correspondence

- `V-dep-Gc-v7.tex` (`arXiv:2311.00730`):
  - Section 4.2: strip domain `\Omega_H` and boundaries `\Gamma_H^\pm`
    (lines 784–787), time-dependent strip F-PFM BVP `\eqref{bvp}`, traveling-wave ansatz and
    stationary system `\eqref{tweq}`, horizontal shift invariance (lines 854–857), regularized
    crack-length and elastic-energy increments `L_\vep(t)` and `E_\vep(t)` (lines 864–915),
    traveling-wave energy dissipation identity `\eqref{ediV}`, and effective fracture energy
    `G_c^\vep` (`\eqref{Gcep}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00730

open MeasureTheory Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace ENNReal Topology

/-! ### 1. Traveling Wave Solution on the Infinite Strip `\Omega_H` -/

section TravelingWaveStrip

/-- Infinite strip domain `\Omega_H := \mathbb{R} \times (-H, H) \subset \mathbb{R}^2`
(`\label{Subsec:TS}`, line 785). -/
def stripDomain (H : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 1| < H}

/-- Unfolding identity for `stripDomain`. -/
theorem stripDomain_def (H : ℝ) :
    stripDomain H = {x : EuclideanSpace ℝ (Fin 2) | |x 1| < H} := by rfl

/-- Membership characterization for `stripDomain H`. -/
@[simp, grind =]
theorem mem_stripDomain_iff {H : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripDomain H ↔ |x 1| < H := by rfl

/-- `stripDomain H` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_stripDomain (H : ℝ) : IsOpen (stripDomain H) :=
  isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 1).abs)

/-- `stripDomain H` is measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_stripDomain (H : ℝ) : MeasurableSet (stripDomain H) :=
  (isOpen_stripDomain H).measurableSet

/-- Upper boundary `\Gamma_H^+ := \{x = (x_1, x_2)^T \in \mathbb{R}^2 : x_2 = H\}`
(`\label{Subsec:TS}`, line 787). -/
def stripBoundaryTop (H : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = H}

/-- Unfolding identity for `stripBoundaryTop`. -/
theorem stripBoundaryTop_def (H : ℝ) :
    stripBoundaryTop H = {x : EuclideanSpace ℝ (Fin 2) | x 1 = H} := by rfl

/-- Membership characterization for `stripBoundaryTop H`. -/
@[simp, grind =]
theorem mem_stripBoundaryTop_iff {H : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripBoundaryTop H ↔ x 1 = H := by rfl

/-- Lower boundary `\Gamma_H^- := \{x = (x_1, x_2)^T \in \mathbb{R}^2 : x_2 = -H\}`
(`\label{Subsec:TS}`, line 787). -/
def stripBoundaryBottom (H : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = -H}

/-- Unfolding identity for `stripBoundaryBottom`. -/
theorem stripBoundaryBottom_def (H : ℝ) :
    stripBoundaryBottom H = {x : EuclideanSpace ℝ (Fin 2) | x 1 = -H} := by rfl

/-- Membership characterization for `stripBoundaryBottom H`. -/
@[simp, grind =]
theorem mem_stripBoundaryBottom_iff {H : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stripBoundaryBottom H ↔ x 1 = -H := by rfl

/-- First coordinate partial derivative `\partial_1 f(x) = \partial_{x_1} f(x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def partial1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fderiv ℝ f x (EuclideanSpace.single 0 1)

/-- Unfolding identity for `partial1`. -/
theorem partial1_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    partial1 f x = fderiv ℝ f x (EuclideanSpace.single 0 1) := by rfl

/-- Second coordinate partial derivative `\partial_2 f(x) = \partial_{x_2} f(x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def partial2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fderiv ℝ f x (EuclideanSpace.single 1 1)

/-- Unfolding identity for `partial2`. -/
theorem partial2_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    partial2 f x = fderiv ℝ f x (EuclideanSpace.single 1 1) := by rfl

/-- Traveling-wave evaluation `\bar{f}(x_1 - V t, x_2)` (`\label{Subsec:TS}`, lines 828–829). -/
noncomputable def travelingWaveProfile {F : Type*} (fBar : EuclideanSpace ℝ (Fin 2) → F)
    (V t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))

/-- Unfolding identity for `travelingWaveProfile`. -/
theorem travelingWaveProfile_def {F : Type*} (fBar : EuclideanSpace ℝ (Fin 2) → F)
    (V t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    travelingWaveProfile fBar V t x =
      fBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by rfl

private lemma movingCoord_eq_sub (V t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1) =
      x - EuclideanSpace.single 0 (V * t) := by
  ext i; fin_cases i <;> simp

/-- `travelingWaveProfile fBar V t x` equals `fBar (x - EuclideanSpace.single 0 (V * t))`. -/
theorem travelingWaveProfile_eq_sub {F : Type*} (fBar : EuclideanSpace ℝ (Fin 2) → F)
    (V t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    travelingWaveProfile fBar V t x = fBar (x - EuclideanSpace.single 0 (V * t)) := by
  rw [travelingWaveProfile_def, movingCoord_eq_sub]

/-- Temporal derivative of a scalar traveling wave:
`\partial_t (\bar{z}(x_1 - V t, x_2)) = -V \partial_1 \bar{z}(\xi)` (`\label{Subsec:TS}`,
line 833). -/
theorem hasDerivAt_travelingWaveProfile {zBar : EuclideanSpace ℝ (Fin 2) → ℝ} {V t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hzBar : DifferentiableAt ℝ zBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    HasDerivAt (fun s ↦ travelingWaveProfile zBar V s x)
      (-V * partial1 zBar
        (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hpath : HasDerivAt
      (fun s : ℝ ↦ EuclideanSpace.single 0 (x 0 - V * s) + EuclideanSpace.single 1 (x 1))
      (-V • e0) t := by
    have heq :
        (fun s : ℝ ↦ EuclideanSpace.single 0 (x 0 - V * s) + EuclideanSpace.single 1 (x 1)) =
        fun s : ℝ ↦ (x 0 • e0 + x 1 • e1) + s • (-V • e0) := by
      ext s i; fin_cases i <;> simp [e0, e1, sub_eq_add_neg, mul_comm]
    rw [heq]
    exact (((hasDerivAt_id' t).smul_const (-V • e0)).const_add
      (x 0 • e0 + x 1 • e1)).congr_deriv (one_smul ℝ _)
  refine (hzBar.hasFDerivAt.comp_hasDerivAt t hpath).congr_deriv ?_
  rw [map_smul, smul_eq_mul, partial1_def]

private lemma fderiv_travelingWaveProfile {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fBar : EuclideanSpace ℝ (Fin 2) → F} {V t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hfBar : DifferentiableAt ℝ fBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    fderiv ℝ (travelingWaveProfile fBar V t) x =
      fderiv ℝ fBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  have heq : travelingWaveProfile fBar V t = fun y ↦ fBar (y - EuclideanSpace.single 0 (V * t)) :=
    funext fun y ↦ travelingWaveProfile_eq_sub fBar V t y
  rw [heq]; rw [movingCoord_eq_sub V t x] at hfBar ⊢
  have hshift : HasFDerivAt (fun y ↦ y - EuclideanSpace.single 0 (V * t))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).sub_const (EuclideanSpace.single 0 (V * t))
  exact (hfBar.hasFDerivAt.comp x hshift).fderiv.trans (ContinuousLinearMap.comp_id _)

/-- First spatial partial derivative invariance in the moving frame. -/
theorem partial1_travelingWaveProfile {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fBar : EuclideanSpace ℝ (Fin 2) → F} {V t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hfBar : DifferentiableAt ℝ fBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    partial1 (travelingWaveProfile fBar V t) x =
      partial1 fBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  rw [partial1_def, partial1_def, fderiv_travelingWaveProfile hfBar]

/-- Second spatial partial derivative invariance in the moving frame. -/
theorem partial2_travelingWaveProfile {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fBar : EuclideanSpace ℝ (Fin 2) → F} {V t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hfBar : DifferentiableAt ℝ fBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    partial2 (travelingWaveProfile fBar V t) x =
      partial2 fBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  rw [partial2_def, partial2_def, fderiv_travelingWaveProfile hfBar]

/-- Spatial gradient invariance `\nabla z(x, t) = \nabla \bar{z}(\xi)` in the moving frame. -/
theorem scalarGrad_travelingWaveProfile {zBar : EuclideanSpace ℝ (Fin 2) → ℝ} {V t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hzBar : DifferentiableAt ℝ zBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    scalarGrad (travelingWaveProfile zBar V t) x =
      scalarGrad zBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  rw [scalarGrad_def, scalarGrad_def, fderiv_travelingWaveProfile hzBar]

/-- Spatial Laplacian invariance `\Delta z(x, t) = \Delta \bar{z}(\xi)` in the moving frame. -/
theorem scalarLaplacian_travelingWaveProfile {zBar : EuclideanSpace ℝ (Fin 2) → ℝ} {V t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hzBar : ∀ y, DifferentiableAt ℝ zBar y)
    (hzBar2 : ∀ i : Fin 2, DifferentiableAt ℝ
      (fun η ↦ fderiv ℝ zBar η (EuclideanSpace.single i 1))
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    scalarLaplacian (travelingWaveProfile zBar V t) x =
      scalarLaplacian zBar
        (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  rw [scalarLaplacian_def, scalarLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfn : (fun y ↦ fderiv ℝ (travelingWaveProfile zBar V t) y (EuclideanSpace.single i 1)) =
      travelingWaveProfile (fun η ↦ fderiv ℝ zBar η (EuclideanSpace.single i 1)) V t := by
    ext y; rw [fderiv_travelingWaveProfile (hzBar _), travelingWaveProfile_def]
  rw [hfn, fderiv_travelingWaveProfile (hzBar2 i)]

/-- Infinitesimal strain invariance `e[u(\cdot, t)](x) = e[\bar{u}](\xi)` in the moving frame. -/
theorem pfmStrain_travelingWaveProfile
    {uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {V t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (huBar : DifferentiableAt ℝ uBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    pfmStrain (travelingWaveProfile uBar V t) x =
      pfmStrain uBar (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  have hmat : Matrix.deformationMatrix (travelingWaveProfile uBar V t) x =
      Matrix.deformationMatrix uBar
        (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
    apply Matrix.toEuclideanLin.injective; ext v
    simp only [Matrix.deformationMatrix_mulVec]; rw [fderiv_travelingWaveProfile huBar]
  rw [pfmStrain_def, pfmStrain_def, hmat]

/-- Cauchy stress invariance `\sigma[u(\cdot, t)](x) = \sigma[\bar{u}](\xi)` in the moving frame. -/
theorem pfmStress_travelingWaveProfile (C : FourthOrderTensor (Fin 2))
    {uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {V t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (huBar : DifferentiableAt ℝ uBar
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :
    pfmStress C (travelingWaveProfile uBar V t) x =
      pfmStress C uBar
        (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) := by
  rw [pfmStress_def, pfmStress_def, pfmStrain_travelingWaveProfile huBar]

/-- Horizontal shift invariance of traveling-wave profiles (`\label{Subsec:TS}`, lines 854–857):
shifting `\bar{f}(\xi)` to `\bar{f}(\xi - (c, 0)^T)` corresponds to shifting `t` to `t - c / V`. -/
theorem travelingWaveProfile_shift_invariance {F : Type*}
    (fBar : EuclideanSpace ℝ (Fin 2) → F) {V : ℝ} (hV : V ≠ 0) (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    travelingWaveProfile fBar V t x =
      travelingWaveProfile (fun η ↦ fBar (η - EuclideanSpace.single 0 c)) V (t - c / V) x := by
  rw [travelingWaveProfile_eq_sub, travelingWaveProfile_eq_sub]
  congr 1; ext i; fin_cases i
  · simp [mul_sub, mul_div_cancel₀ c hV]; ring
  · simp

/-- **Equivalence between the Time-Dependent Strip F-PFM BVP (`\eqref{bvp}`) and the Stationary
Traveling-Wave System (`\eqref{tweq}`, lines 835–845)**: for a traveling-wave ansatz
`(u(x, t), z(x, t)) = (\bar{u}(\xi), \bar{z}(\xi))` with `V > 0`, `\alpha > 0`, and
`0 < -V \partial_1 \bar{z}`, `(u, z)` solves the time-dependent strip F-PFM system on
`\Omega_H \times \mathbb{R}` if and only if `(\bar{u}, \bar{z}, V)` solves `\eqref{tweq}` on
`\Omega_H`. -/
theorem travelingWave_strip_bvp_iff_stationary
    {C : FourthOrderTensor (Fin 2)} {H a α Gc ε V : ℝ} (hα : 0 < α)
    {uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {zBar : EuclideanSpace ℝ (Fin 2) → ℝ}
    {divStressBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (huBar : ∀ ξ, DifferentiableAt ℝ uBar ξ) (hzBar : ∀ ξ, DifferentiableAt ℝ zBar ξ)
    (hzBar2 : ∀ i : Fin 2, ∀ ξ,
      DifferentiableAt ℝ (fun η ↦ fderiv ℝ zBar η (EuclideanSpace.single i 1)) ξ)
    (hirrev : ∀ ξ ∈ stripDomain H, 0 < -V * partial1 zBar ξ) :
    ((∀ t : ℝ, ∀ x ∈ stripDomain H, -travelingWaveProfile divStressBar V t x = 0) ∧
      (∀ t : ℝ, ∀ x ∈ stripDomain H,
        α * (-V * partial1 zBar
          (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) =
        posPart (Gc * (ε * scalarLaplacian (travelingWaveProfile zBar V t) x -
          travelingWaveProfile zBar V t x / ε) +
          (1 - travelingWaveProfile zBar V t x) *
            ⟪pfmStress C (travelingWaveProfile uBar V t) x,
              pfmStrain (travelingWaveProfile uBar V t) x⟫_ℝ)) ∧
      (∀ t : ℝ, ∀ x ∈ stripBoundaryTop H,
        travelingWaveProfile uBar V t x = EuclideanSpace.single 1 a) ∧
      (∀ t : ℝ, ∀ x ∈ stripBoundaryBottom H,
        travelingWaveProfile uBar V t x = EuclideanSpace.single 1 (-a)) ∧
      (∀ t : ℝ, ∀ x ∈ stripBoundaryTop H ∪ stripBoundaryBottom H,
        partial2 (travelingWaveProfile zBar V t) x = 0)) ↔
    ((∀ ξ ∈ stripDomain H, -divStressBar ξ = 0) ∧
      (∀ ξ ∈ stripDomain H,
        -α * V * partial1 zBar ξ =
        Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε) +
          (1 - zBar ξ) * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ) ∧
      (∀ ξ ∈ stripBoundaryTop H, uBar ξ = EuclideanSpace.single 1 a) ∧
      (∀ ξ ∈ stripBoundaryBottom H, uBar ξ = EuclideanSpace.single 1 (-a)) ∧
      (∀ ξ ∈ stripBoundaryTop H ∪ stripBoundaryBottom H, partial2 zBar ξ = 0)) := by
  have hmem_strip : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) ∈ stripDomain H ↔
        x ∈ stripDomain H := fun _ _ ↦ by simp [stripDomain]
  have hmem_top : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) ∈
        stripBoundaryTop H ↔ x ∈ stripBoundaryTop H := fun _ _ ↦ by simp [stripBoundaryTop]
  have hmem_bot : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) ∈
        stripBoundaryBottom H ↔ x ∈ stripBoundaryBottom H := fun _ _ ↦ by
    simp [stripBoundaryBottom]
  let ξ₀ (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    ξ + EuclideanSpace.single 0 (V * 0)
  have hξ₀ : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.single 0 ((ξ₀ ξ) 0 - V * 0) + EuclideanSpace.single 1 ((ξ₀ ξ) 1) = ξ :=
    fun ξ ↦ by rw [movingCoord_eq_sub]; simp [ξ₀]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have h := h1 0 (ξ₀ ξ) ((hmem_strip 0 (ξ₀ ξ)).mp (by rwa [hξ₀ ξ]))
      rwa [travelingWaveProfile_def, hξ₀ ξ] at h
    · have h := h2 0 (ξ₀ ξ) ((hmem_strip 0 (ξ₀ ξ)).mp (by rwa [hξ₀ ξ]))
      rw [hξ₀ ξ, scalarLaplacian_travelingWaveProfile hzBar (fun i ↦ hzBar2 i _),
        pfmStress_travelingWaveProfile C (huBar _), pfmStrain_travelingWaveProfile (huBar _),
        travelingWaveProfile_def, hξ₀ ξ, posPart_def] at h
      have hpos : 0 < α * (-V * partial1 zBar ξ) := mul_pos hα (hirrev ξ hξ)
      by_cases hc : 0 ≤ Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε) +
          (1 - zBar ξ) * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ
      · rw [max_eq_left hc] at h; linarith
      · rw [max_eq_right (le_of_not_ge hc)] at h; linarith
    · have h := h3 0 (ξ₀ ξ) ((hmem_top 0 (ξ₀ ξ)).mp (by rwa [hξ₀ ξ]))
      rwa [travelingWaveProfile_def, hξ₀ ξ] at h
    · have h := h4 0 (ξ₀ ξ) ((hmem_bot 0 (ξ₀ ξ)).mp (by rwa [hξ₀ ξ]))
      rwa [travelingWaveProfile_def, hξ₀ ξ] at h
    · have hx : ξ₀ ξ ∈ stripBoundaryTop H ∪ stripBoundaryBottom H := by
        rcases hξ with ht | hb
        · exact Or.inl ((hmem_top 0 (ξ₀ ξ)).mp (by rwa [hξ₀ ξ]))
        · exact Or.inr ((hmem_bot 0 (ξ₀ ξ)).mp (by rwa [hξ₀ ξ]))
      have h := h5 0 (ξ₀ ξ) hx
      rwa [partial2_travelingWaveProfile (hzBar _), hξ₀ ξ] at h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun t x hx ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
    · exact h1 _ ((hmem_strip t x).mpr hx)
    · have hξ : (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) ∈
          stripDomain H := (hmem_strip t x).mpr hx
      rw [scalarLaplacian_travelingWaveProfile hzBar (fun i ↦ hzBar2 i _),
        pfmStress_travelingWaveProfile C (huBar _), pfmStrain_travelingWaveProfile (huBar _),
        travelingWaveProfile_def]
      have hnonneg : 0 ≤ α * (-V * partial1 zBar
          (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) :=
        mul_nonneg hα.le (hirrev _ hξ).le
      rw [← posPart_eq_self hnonneg]; congr 1; linarith [h2 _ hξ]
    · exact h3 _ ((hmem_top t x).mpr hx)
    · exact h4 _ ((hmem_bot t x).mpr hx)
    · rw [partial2_travelingWaveProfile (hzBar _)]
      rcases hx with ht | hb
      · exact h5 _ (Or.inl ((hmem_top t x).mpr ht))
      · exact h5 _ (Or.inr ((hmem_bot t x).mpr hb))

/-- Regularized crack-length increment `L_\varepsilon(t)` on `\Omega_H` (`\label{Subsec:TS}`,
line 864). -/
noncomputable def waveCrackLengthIncrement (H ε V t : ℝ)
    (zBar : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in stripDomain H,
    ((ε * ‖scalarGrad (travelingWaveProfile zBar V t) x‖ ^ 2 +
        travelingWaveProfile zBar V t x ^ 2 / ε) -
      (ε * ‖scalarGrad (travelingWaveProfile zBar V 0) x‖ ^ 2 +
        travelingWaveProfile zBar V 0 x ^ 2 / ε))

/-- Unfolding identity for `waveCrackLengthIncrement`. -/
theorem waveCrackLengthIncrement_def (H ε V t : ℝ) (zBar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    waveCrackLengthIncrement H ε V t zBar =
      (1 / 2 : ℝ) * ∫ x in stripDomain H,
        ((ε * ‖scalarGrad (travelingWaveProfile zBar V t) x‖ ^ 2 +
            travelingWaveProfile zBar V t x ^ 2 / ε) -
          (ε * ‖scalarGrad (travelingWaveProfile zBar V 0) x‖ ^ 2 +
            travelingWaveProfile zBar V 0 x ^ 2 / ε)) := by rfl

/-- Regularized elastic-energy increment `E_\varepsilon(t)` on `\Omega_H` (`\label{Subsec:TS}`,
line 886). -/
noncomputable def waveElasticEnergyIncrement (C : FourthOrderTensor (Fin 2)) (H V t : ℝ)
    (uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (zBar : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in stripDomain H,
    ((1 - travelingWaveProfile zBar V t x) ^ 2 *
        ⟪pfmStress C (travelingWaveProfile uBar V t) x,
          pfmStrain (travelingWaveProfile uBar V t) x⟫_ℝ -
      (1 - travelingWaveProfile zBar V 0 x) ^ 2 *
        ⟪pfmStress C (travelingWaveProfile uBar V 0) x,
          pfmStrain (travelingWaveProfile uBar V 0) x⟫_ℝ)

/-- Unfolding identity for `waveElasticEnergyIncrement`. -/
theorem waveElasticEnergyIncrement_def (C : FourthOrderTensor (Fin 2)) (H V t : ℝ)
    (uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (zBar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    waveElasticEnergyIncrement C H V t uBar zBar =
      (1 / 2 : ℝ) * ∫ x in stripDomain H,
        ((1 - travelingWaveProfile zBar V t x) ^ 2 *
            ⟪pfmStress C (travelingWaveProfile uBar V t) x,
              pfmStrain (travelingWaveProfile uBar V t) x⟫_ℝ -
          (1 - travelingWaveProfile zBar V 0 x) ^ 2 *
            ⟪pfmStress C (travelingWaveProfile uBar V 0) x,
              pfmStrain (travelingWaveProfile uBar V 0) x⟫_ℝ) := by rfl

private lemma stripDomain_integral_sub_right (H a : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in stripDomain H, g (x - EuclideanSpace.single 0 a) = ∫ ξ in stripDomain H, g ξ := by
  have hmeas := measurableSet_stripDomain H
  rw [← integral_indicator hmeas, ← integral_indicator hmeas]
  have hind : ∀ x : EuclideanSpace ℝ (Fin 2),
      (stripDomain H).indicator (fun y ↦ g (y - EuclideanSpace.single 0 a)) x =
        (stripDomain H).indicator g (x - EuclideanSpace.single 0 a) := fun x ↦ by
    by_cases hx : x ∈ stripDomain H
    · have hx' : x - EuclideanSpace.single 0 a ∈ stripDomain H := by simpa [stripDomain] using hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x - EuclideanSpace.single 0 a ∉ stripDomain H := by simpa [stripDomain] using hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  simp_rw [hind]
  exact integral_sub_right_eq_self ((stripDomain H).indicator g) (EuclideanSpace.single 0 a)

/-- **Crack-Length Increment Rate (`\label{Subsec:TS}`, line 879)**:
`L'_\varepsilon(t) = V \int_{\Omega_H} (\varepsilon \Delta \bar{z} - \bar{z} / \varepsilon)`
`\partial_1 \bar{z} \, d\xi`. -/
theorem hasDerivAt_waveCrackLengthIncrement {H ε V t : ℝ}
    {zBar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : HasDerivAt
      (fun s ↦ ∫ x in stripDomain H,
        ((ε * ‖scalarGrad (travelingWaveProfile zBar V s) x‖ ^ 2 +
            travelingWaveProfile zBar V s x ^ 2 / ε) -
          (ε * ‖scalarGrad (travelingWaveProfile zBar V 0) x‖ ^ 2 +
            travelingWaveProfile zBar V 0 x ^ 2 / ε)))
      (∫ x in stripDomain H,
        (-2 * V *
          (ε * ⟪scalarGrad zBar (x - EuclideanSpace.single 0 (V * t)),
              scalarGrad (partial1 zBar) (x - EuclideanSpace.single 0 (V * t))⟫_ℝ +
            zBar (x - EuclideanSpace.single 0 (V * t)) *
              partial1 zBar (x - EuclideanSpace.single 0 (V * t)) / ε))) t)
    (hgreen_strip :
      ∫ ξ in stripDomain H, ⟪scalarGrad zBar ξ, scalarGrad (partial1 zBar) ξ⟫_ℝ =
        -(∫ ξ in stripDomain H, scalarLaplacian zBar ξ * partial1 zBar ξ))
    (hint_grad : IntegrableOn
      (fun ξ ↦ ε * ⟪scalarGrad zBar ξ, scalarGrad (partial1 zBar) ξ⟫_ℝ) (stripDomain H))
    (hint_val : IntegrableOn (fun ξ ↦ zBar ξ * partial1 zBar ξ / ε) (stripDomain H))
    (hint_lap : IntegrableOn (fun ξ ↦ ε * (scalarLaplacian zBar ξ * partial1 zBar ξ))
      (stripDomain H)) :
    HasDerivAt (fun s ↦ waveCrackLengthIncrement H ε V s zBar)
      (V * ∫ ξ in stripDomain H,
        (ε * scalarLaplacian zBar ξ - zBar ξ / ε) * partial1 zBar ξ) t := by
  refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  change (1 / 2 : ℝ) * ∫ x in stripDomain H, (-2 * V) *
    (ε * ⟪scalarGrad zBar (x - EuclideanSpace.single 0 (V * t)),
        scalarGrad (partial1 zBar) (x - EuclideanSpace.single 0 (V * t))⟫_ℝ +
      zBar (x - EuclideanSpace.single 0 (V * t)) *
        partial1 zBar (x - EuclideanSpace.single 0 (V * t)) / ε) = _
  have hsub : (-(∫ ξ in stripDomain H, ε * (scalarLaplacian zBar ξ * partial1 zBar ξ))) +
      ∫ ξ in stripDomain H, zBar ξ * partial1 zBar ξ / ε =
      -((∫ ξ in stripDomain H, ε * (scalarLaplacian zBar ξ * partial1 zBar ξ)) -
        ∫ ξ in stripDomain H, zBar ξ * partial1 zBar ξ / ε) := by ring
  rw [integral_const_mul (-2 * V),
    stripDomain_integral_sub_right H (V * t)
      (fun ξ ↦ ε * ⟪scalarGrad zBar ξ, scalarGrad (partial1 zBar) ξ⟫_ℝ +
        zBar ξ * partial1 zBar ξ / ε),
    integral_add hint_grad hint_val, integral_const_mul ε, hgreen_strip, mul_neg,
    ← integral_const_mul ε, hsub, ← integral_sub hint_lap hint_val]
  have hint_eq :
      ∫ ξ in stripDomain H,
        (ε * (scalarLaplacian zBar ξ * partial1 zBar ξ) - zBar ξ * partial1 zBar ξ / ε) =
      ∫ ξ in stripDomain H, (ε * scalarLaplacian zBar ξ - zBar ξ / ε) * partial1 zBar ξ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hint_eq]; ring

/-- **Elastic-Energy Increment Rate (`\label{Subsec:TS}`, line 910)**:
`E'_\varepsilon(t) = -V \int_{\Omega_H} \{\alpha V \partial_1 \bar{z} + G_c (\varepsilon \Delta`
`\bar{z} - \bar{z} / \varepsilon)\} \partial_1 \bar{z} \, d\xi`. -/
theorem hasDerivAt_waveElasticEnergyIncrement {C : FourthOrderTensor (Fin 2)}
    {H α Gc ε V t : ℝ}
    {uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {zBar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : HasDerivAt
      (fun s ↦ ∫ x in stripDomain H,
        ((1 - travelingWaveProfile zBar V s x) ^ 2 *
            ⟪pfmStress C (travelingWaveProfile uBar V s) x,
              pfmStrain (travelingWaveProfile uBar V s) x⟫_ℝ -
          (1 - travelingWaveProfile zBar V 0 x) ^ 2 *
            ⟪pfmStress C (travelingWaveProfile uBar V 0) x,
              pfmStrain (travelingWaveProfile uBar V 0) x⟫_ℝ))
      (∫ x in stripDomain H,
        (2 * V * (1 - zBar (x - EuclideanSpace.single 0 (V * t))) *
            partial1 zBar (x - EuclideanSpace.single 0 (V * t)) *
            ⟪pfmStress C uBar (x - EuclideanSpace.single 0 (V * t)),
              pfmStrain uBar (x - EuclideanSpace.single 0 (V * t))⟫_ℝ +
          2 * (1 - zBar (x - EuclideanSpace.single 0 (V * t))) ^ 2 *
            ⟪pfmStress C uBar (x - EuclideanSpace.single 0 (V * t)),
              pfmStrain (fun η ↦ (-V) • partial1 uBar η)
                (x - EuclideanSpace.single 0 (V * t))⟫_ℝ)) t)
    (heq_strip :
      ∫ ξ in stripDomain H,
        (1 - zBar ξ) ^ 2 * ⟪pfmStress C uBar ξ, pfmStrain (fun η ↦ (-V) • partial1 uBar η) ξ⟫_ℝ =
      0)
    (htw : ∀ ξ ∈ stripDomain H,
      -α * V * partial1 zBar ξ =
        Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε) +
          (1 - zBar ξ) * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ)
    (hint_w : IntegrableOn
      (fun ξ ↦ (1 - zBar ξ) * partial1 zBar ξ * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ)
      (stripDomain H))
    (hint_u : IntegrableOn
      (fun ξ ↦
        (1 - zBar ξ) ^ 2 * ⟪pfmStress C uBar ξ, pfmStrain (fun η ↦ (-V) • partial1 uBar η) ξ⟫_ℝ)
      (stripDomain H)) :
    HasDerivAt (fun s ↦ waveElasticEnergyIncrement C H V s uBar zBar)
      (-V * ∫ ξ in stripDomain H,
        (α * V * partial1 zBar ξ + Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε)) *
          partial1 zBar ξ) t := by
  refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    2 * V * (1 - zBar ξ) * partial1 zBar ξ * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ +
      2 * (1 - zBar ξ) ^ 2 *
        ⟪pfmStress C uBar ξ, pfmStrain (fun η ↦ (-V) • partial1 uBar η) ξ⟫_ℝ
  have htrans : ∫ x in stripDomain H, g (x - EuclideanSpace.single 0 (V * t)) =
      ∫ ξ in stripDomain H, g ξ := stripDomain_integral_sub_right H (V * t) g
  change (1 / 2 : ℝ) * ∫ x in stripDomain H, g (x - EuclideanSpace.single 0 (V * t)) = _
  rw [htrans]
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      g ξ = (2 * V) *
          ((1 - zBar ξ) * partial1 zBar ξ * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ) +
        2 * ((1 - zBar ξ) ^ 2 *
          ⟪pfmStress C uBar ξ, pfmStrain (fun η ↦ (-V) • partial1 uBar η) ξ⟫_ℝ) := fun _ ↦ by
    dsimp only [g]; ring
  simp_rw [hpt]
  rw [integral_add (hint_w.const_mul (2 * V)) (hint_u.const_mul 2),
    integral_const_mul (2 * V), integral_const_mul 2, heq_strip, mul_zero, add_zero]
  have heq_tw :
      ∫ ξ in stripDomain H,
        (1 - zBar ξ) * partial1 zBar ξ * ⟪pfmStress C uBar ξ, pfmStrain uBar ξ⟫_ℝ =
      -(∫ ξ in stripDomain H,
        (α * V * partial1 zBar ξ + Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε)) *
          partial1 zBar ξ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_stripDomain H) fun ξ hξ ↦ ?_
    have h := htw ξ hξ
    linear_combination -partial1 zBar ξ * h
  rw [heq_tw]; ring

/-- **Traveling-Wave Energy Dissipation Identity (`\eqref{ediV}`,
line 920)**: along a traveling wave with speed `V`,
`\frac{d}{dt}(E_\varepsilon(t) + G_c L_\varepsilon(t)) = -\alpha \beta V^2` where
`\beta := \int_{\Omega_H} |\partial_1 \bar{z}|^2 \, d\xi`. -/
theorem hasDerivAt_waveTotalEnergyIncrement {C : FourthOrderTensor (Fin 2)}
    {H α Gc ε V t : ℝ}
    {uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {zBar : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hdE : HasDerivAt (fun s ↦ waveElasticEnergyIncrement C H V s uBar zBar)
      (-V * ∫ ξ in stripDomain H,
        (α * V * partial1 zBar ξ + Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε)) *
          partial1 zBar ξ) t)
    (hdL : HasDerivAt (fun s ↦ waveCrackLengthIncrement H ε V s zBar)
      (V * ∫ ξ in stripDomain H,
        (ε * scalarLaplacian zBar ξ - zBar ξ / ε) * partial1 zBar ξ) t)
    (hint_beta : IntegrableOn (fun ξ ↦ (partial1 zBar ξ) ^ 2) (stripDomain H))
    (hint_lap : IntegrableOn
      (fun ξ ↦ (ε * scalarLaplacian zBar ξ - zBar ξ / ε) * partial1 zBar ξ) (stripDomain H)) :
    HasDerivAt
      (fun s ↦ waveElasticEnergyIncrement C H V s uBar zBar +
        Gc * waveCrackLengthIncrement H ε V s zBar)
      (-α * (∫ ξ in stripDomain H, (partial1 zBar ξ) ^ 2) * V ^ 2) t := by
  refine (hdE.add (hdL.const_mul Gc)).congr_deriv ?_
  have hint_eq :
      ∫ ξ in stripDomain H,
        (α * V * partial1 zBar ξ + Gc * (ε * scalarLaplacian zBar ξ - zBar ξ / ε)) *
          partial1 zBar ξ =
      (α * V) * (∫ ξ in stripDomain H, (partial1 zBar ξ) ^ 2) +
        Gc * ∫ ξ in stripDomain H,
          (ε * scalarLaplacian zBar ξ - zBar ξ / ε) * partial1 zBar ξ := by
    rw [← integral_const_mul (α * V), ← integral_const_mul Gc,
      ← integral_add (hint_beta.const_mul (α * V)) (hint_lap.const_mul Gc)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hint_eq]; ring

/-- Effective fracture energy `G_c^\varepsilon := -E'_\varepsilon(t) / V` (`\label{Subsec:TS}`,
line 934). -/
noncomputable def effectiveFractureEnergy (E' V : ℝ) : ℝ := -(E' / V)

/-- Unfolding identity for `effectiveFractureEnergy`. -/
theorem effectiveFractureEnergy_def (E' V : ℝ) :
    effectiveFractureEnergy E' V = -(E' / V) := by rfl

/-- **Effective Fracture Energy Identity (`\eqref{Gcep}`, line 939)**:
for `V \neq 0`, if `E' + G_c L' = -\alpha \beta V^2`, then
`G_c^\varepsilon := -E' / V = G_c (L' / V) + \alpha \beta V`. -/
theorem effectiveFractureEnergy_eq {Gc α β V E' L' : ℝ} (hV : V ≠ 0)
    (hedi : E' + Gc * L' = -α * β * V ^ 2) :
    effectiveFractureEnergy E' V = Gc * (L' / V) + α * β * V := by
  rw [effectiveFractureEnergy_def]; field_simp [hV]; linarith

end TravelingWaveStrip

/-! ### 2. Non-Degenerate Traveling-Wave Benchmark on `stripDomain 1` -/

section StripBenchmark

/-- Concrete smooth phase-field profile `\bar{z}(\xi) = \exp(-\xi_1^2) (1 - \xi_2^2)^2` on the
unit-half-width strip `\Omega_1 = \mathbb{R} \times (-1, 1)`. -/
noncomputable def stripBenchmarkPhase (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-ξ 0 ^ 2) * (1 - ξ 1 ^ 2) ^ 2

/-- Unfolding identity for `stripBenchmarkPhase`. -/
theorem stripBenchmarkPhase_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    stripBenchmarkPhase ξ = Real.exp (-ξ 0 ^ 2) * (1 - ξ 1 ^ 2) ^ 2 := by rfl

/-- Concrete smooth pure-shear displacement `\bar{u}(\xi) = (0, \xi_2)^T` on `\Omega_1`,
matching the boundary conditions `\bar{u} = (0, \pm 1)^T` on `\Gamma_1^\pm`. -/
noncomputable def stripBenchmarkDisp (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 (ξ 1)

/-- Unfolding identity for `stripBenchmarkDisp`. -/
theorem stripBenchmarkDisp_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    stripBenchmarkDisp ξ = EuclideanSpace.single 1 (ξ 1) := by rfl

private lemma hasFDerivAt_coord (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) ξ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt

private lemma hasFDerivAt_stripBenchmarkPhase (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt stripBenchmarkPhase
      ((-2 * ξ 0 * Real.exp (-ξ 0 ^ 2) * (1 - ξ 1 ^ 2) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (Real.exp (-ξ 0 ^ 2) * (-4 * ξ 1 * (1 - ξ 1 ^ 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ξ := by
  have h0 := hasFDerivAt_coord 0 ξ
  have h1 := hasFDerivAt_coord 1 ξ
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-y 0 ^ 2))
      (Real.exp (-ξ 0 ^ 2) •
        (-(((2 : ℕ) • ξ 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))) ξ :=
    ((h0.pow 2).neg).exp
  have hpoly : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - y 1 ^ 2) ^ 2)
      (((2 : ℕ) • (1 - ξ 1 ^ 2) ^ (2 - 1)) •
        (-(((2 : ℕ) • ξ 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))) ξ := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - y 1 ^ 2)
        (-(((2 : ℕ) • ξ 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) ξ := by
      simpa [sub_eq_add_neg] using ((h1.pow 2).neg).const_add (1 : ℝ)
    exact hsub.pow 2
  refine (hexp.mul hpoly).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, neg_apply, EuclideanSpace.proj,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

private lemma differentiableAt_stripBenchmarkPhase (ξ : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ stripBenchmarkPhase ξ :=
  (hasFDerivAt_stripBenchmarkPhase ξ).differentiableAt

private lemma partial1_stripBenchmarkPhase (ξ : EuclideanSpace ℝ (Fin 2)) :
    partial1 stripBenchmarkPhase ξ = -2 * ξ 0 * Real.exp (-ξ 0 ^ 2) * (1 - ξ 1 ^ 2) ^ 2 := by
  rw [partial1_def, (hasFDerivAt_stripBenchmarkPhase ξ).fderiv]; simp

private lemma partial2_stripBenchmarkPhase (ξ : EuclideanSpace ℝ (Fin 2)) :
    partial2 stripBenchmarkPhase ξ = Real.exp (-ξ 0 ^ 2) * (-4 * ξ 1 * (1 - ξ 1 ^ 2)) := by
  rw [partial2_def, (hasFDerivAt_stripBenchmarkPhase ξ).fderiv]; simp

private lemma differentiableAt_stripBenchmarkDisp (ξ : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ stripBenchmarkDisp ξ := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight (EuclideanSpace.single 1 1)
  have heq : stripBenchmarkDisp = L := by ext y i; fin_cases i <;> simp [stripBenchmarkDisp, L]
  rw [heq]; exact L.differentiableAt

/-- Inside `stripDomain 1`, `stripBenchmarkPhase ξ` takes values strictly in `(0, 1]`. -/
theorem stripBenchmarkPhase_mem_Ioc {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ stripDomain 1) :
    stripBenchmarkPhase ξ ∈ Set.Ioc 0 1 := by
  rw [mem_stripDomain_iff, abs_lt] at hξ
  have hy : 0 < 1 - ξ 1 ^ 2 := by nlinarith [hξ.1, hξ.2]
  have hy_le : 1 - ξ 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ξ 1)]
  rw [stripBenchmarkPhase_def, Set.mem_Ioc]
  refine ⟨mul_pos (Real.exp_pos _) (pow_pos hy 2), ?_⟩
  have hexp_le : Real.exp (-ξ 0 ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ξ 0)])
  have hpow_le : (1 - ξ 1 ^ 2) ^ 2 ≤ 1 := by nlinarith
  nlinarith [Real.exp_pos (-ξ 0 ^ 2), pow_nonneg hy.le 2]

/-- On `stripBoundaryTop 1 ∪ stripBoundaryBottom 1`, both `stripBenchmarkPhase` and its normal
derivative `partial2 stripBenchmarkPhase` vanish. -/
theorem stripBenchmarkPhase_boundary {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ stripBoundaryTop 1 ∪ stripBoundaryBottom 1) :
    stripBenchmarkPhase ξ = 0 ∧ partial2 stripBenchmarkPhase ξ = 0 := by
  rw [stripBenchmarkPhase_def, partial2_stripBenchmarkPhase]
  rcases hξ with ht | hb
  · rw [mem_stripBoundaryTop_iff] at ht; simp [ht]
  · rw [mem_stripBoundaryBottom_iff] at hb; simp [hb]

/-- On `stripBoundaryTop 1` and `stripBoundaryBottom 1`, `stripBenchmarkDisp` equals
`(0, 1)^T` and `(0, -1)^T`, respectively. -/
theorem stripBenchmarkDisp_boundary :
    (∀ ξ ∈ stripBoundaryTop 1, stripBenchmarkDisp ξ = EuclideanSpace.single 1 1) ∧
      (∀ ξ ∈ stripBoundaryBottom 1, stripBenchmarkDisp ξ = EuclideanSpace.single 1 (-1)) :=
  ⟨fun ξ hξ ↦ by rw [stripBenchmarkDisp_def, mem_stripBoundaryTop_iff.mp hξ],
   fun ξ hξ ↦ by rw [stripBenchmarkDisp_def, mem_stripBoundaryBottom_iff.mp hξ]⟩

private lemma continuous_sq_partial1_stripBenchmarkPhase :
    Continuous (fun ξ ↦ (partial1 stripBenchmarkPhase ξ) ^ 2) := by
  have heq : (fun ξ ↦ (partial1 stripBenchmarkPhase ξ) ^ 2) =
      fun ξ ↦ (-2 * ξ 0 * Real.exp (-ξ 0 ^ 2) * (1 - ξ 1 ^ 2) ^ 2) ^ 2 :=
    funext fun ξ ↦ by rw [partial1_stripBenchmarkPhase]
  rw [heq]; fun_prop

private lemma integrableOn_sq_partial1_stripBenchmarkPhase :
    IntegrableOn (fun ξ ↦ (partial1 stripBenchmarkPhase ξ) ^ 2) (stripDomain 1) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  let dom : ℝ × ℝ → ℝ := fun p ↦
    (4 * Real.exp (-1 * p.1 ^ 2)) * (Set.Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hdom_int : Integrable dom (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul 4).mul_prod
      ((integrableOn_const (hs := by simp [Real.volume_Ioo])).integrable_indicator
        measurableSet_Ioo)
  have hdom_pull : Integrable (dom ∘ e) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hdom_int
  rw [← integrable_indicator_iff (measurableSet_stripDomain 1)]
  refine hdom_pull.mono'
    (continuous_sq_partial1_stripBenchmarkPhase.aestronglyMeasurable.indicator
      (measurableSet_stripDomain 1))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ stripDomain 1
  · rw [Set.indicator_of_mem hξ, Real.norm_of_nonneg (sq_nonneg _), partial1_stripBenchmarkPhase]
    have hy_mem : ξ 1 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (mem_stripDomain_iff.mp hξ)
    have hy0 : 0 ≤ 1 - ξ 1 ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
    have hy1 : 1 - ξ 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ξ 1)]
    have hy4 : (1 - ξ 1 ^ 2) ^ 4 ≤ 1 := pow_le_one₀ hy0 hy1
    have hx_exp : ξ 0 ^ 2 * Real.exp (-2 * ξ 0 ^ 2) ≤ Real.exp (-1 * ξ 0 ^ 2) := by
      have hle : ξ 0 ^ 2 ≤ Real.exp (ξ 0 ^ 2) :=
        le_trans (by linarith) (Real.add_one_le_exp (ξ 0 ^ 2))
      calc ξ 0 ^ 2 * Real.exp (-2 * ξ 0 ^ 2)
          ≤ Real.exp (ξ 0 ^ 2) * Real.exp (-2 * ξ 0 ^ 2) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
        _ = Real.exp (-1 * ξ 0 ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have he0 : (e ξ).1 = ξ 0 := by rfl
    have he1 : (e ξ).2 = ξ 1 := by rfl
    simp only [Function.comp_apply, dom, he0, he1, Set.indicator_of_mem hy_mem, mul_one]
    calc (-2 * ξ 0 * Real.exp (-ξ 0 ^ 2) * (1 - ξ 1 ^ 2) ^ 2) ^ 2
        = 4 * (ξ 0 ^ 2 * Real.exp (-2 * ξ 0 ^ 2)) * (1 - ξ 1 ^ 2) ^ 4 := by
          rw [show -2 * ξ 0 ^ 2 = (-ξ 0 ^ 2) + (-ξ 0 ^ 2) by ring, Real.exp_add]; ring
      _ ≤ 4 * Real.exp (-1 * ξ 0 ^ 2) * 1 := by gcongr
      _ = 4 * Real.exp (-1 * ξ 0 ^ 2) := mul_one _
  · rw [Set.indicator_of_notMem hξ, norm_zero]
    simp only [Function.comp_apply, dom]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- **Strict Positivity of the Traveling-Wave Dissipation Factor `\beta` (`\label{Subsec:TS}`,
line 926)**: for `stripBenchmarkPhase` on `stripDomain 1`,
`0 < \beta = \int_{\Omega_1} (\partial_1 \bar{z})^2 \, d\xi`. -/
theorem stripBenchmark_kinetic_factor_pos :
    0 < ∫ ξ in stripDomain 1, (partial1 stripBenchmarkPhase ξ) ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    integrableOn_sq_partial1_stripBenchmarkPhase]
  have hopen : IsOpen (Function.support (fun ξ ↦ (partial1 stripBenchmarkPhase ξ) ^ 2) ∩
      stripDomain 1) :=
    (isOpen_ne_fun continuous_sq_partial1_stripBenchmarkPhase continuous_const).inter
      (isOpen_stripDomain 1)
  refine hopen.measure_pos volume ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
  · rw [Function.mem_support, partial1_stripBenchmarkPhase]; simp [Real.exp_ne_zero]
  · simp [stripDomain]

/-- **Joint Satisfiability Benchmark on `stripDomain 1`**: `(stripBenchmarkDisp,
stripBenchmarkPhase)` has strictly positive dissipation factor `\beta > 0`, satisfies the
Dirichlet and Neumann strip boundary conditions, and simultaneously realizes the moving-frame
time derivative, spatial gradient, infinitesimal strain, and shift-invariance identities. -/
theorem stripBenchmark_moving_frame_joint (V c t : ℝ) (hV : V ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (0 < ∫ ξ in stripDomain 1, (partial1 stripBenchmarkPhase ξ) ^ 2) ∧
      HasDerivAt (fun s ↦ travelingWaveProfile stripBenchmarkPhase V s x)
        (-V * partial1 stripBenchmarkPhase
          (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1))) t ∧
      scalarGrad (travelingWaveProfile stripBenchmarkPhase V t) x =
        scalarGrad stripBenchmarkPhase
          (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) ∧
      pfmStrain (travelingWaveProfile stripBenchmarkDisp V t) x =
        pfmStrain stripBenchmarkDisp
          (EuclideanSpace.single 0 (x 0 - V * t) + EuclideanSpace.single 1 (x 1)) ∧
      travelingWaveProfile stripBenchmarkPhase V t x =
        travelingWaveProfile
          (fun η ↦ stripBenchmarkPhase (η - EuclideanSpace.single 0 c)) V (t - c / V) x :=
  ⟨stripBenchmark_kinetic_factor_pos,
   hasDerivAt_travelingWaveProfile (differentiableAt_stripBenchmarkPhase _),
   scalarGrad_travelingWaveProfile (differentiableAt_stripBenchmarkPhase _),
   pfmStrain_travelingWaveProfile (differentiableAt_stripBenchmarkDisp _),
   travelingWaveProfile_shift_invariance stripBenchmarkPhase hV c t x⟩

end StripBenchmark

end Papers.arxiv_2311_00730
