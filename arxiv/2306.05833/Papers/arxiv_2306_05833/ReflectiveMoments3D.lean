module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.IntegralFormulation3D
public import Papers.arxiv_2306_05833.ReflectiveBoundaryUnfolding

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Single-Reflection 3D Moment Equations

Complete formalization of Section 4 (Proposition 2 `\label{prop3}`, eqs. `\eqref{SEE1}` and
`\eqref{REE1}`, compiled lines 349–408) of Pironneau & Tournier (`arXiv:2306.05833v1`), expressing
the 3D mean intensity $J_\nu(\mathbf{x})$ and radiative flux vector $\mathbf{K}_\nu(\mathbf{x})$
under $M$ planar reflective boundaries $\Gamma_1, \dots, \Gamma_M$ via the unfolded boundary and
volume change-of-variables identities (`ReflectiveBoundaryUnfolding.integral_mirror_bdry_eq` and
`ReflectiveFormulation3D.integral_mirror_volume_smul`). For a concrete $M = 1$ open lower unit
half-ball witness, see `HalfBallReflectiveWitness`.

## Main declarations

- Single-reflection characteristic radiance: `reflIntensity3D`, `reflIntensity3D_def`,
  `reflIntensity3D_apply`, `reflIntensity3D_eq_of_mem_mirror`.
- Reflected boundary and volume moment operators (`\eqref{SEE1}` and `\eqref{REE1}`):
  `reflBoundaryMeanIntensity2`, `reflVolumeMeanIntensity`, `reflBoundaryFlux2`,
  `reflVolumeFlux`.
- Proposition 2 (`\label{prop3}`, eq. `\eqref{SEE1}`) & $M = 0$ reduction: `refl_zero_mirrors_eq`,
  `reflMeanIntensity3D_eq` (see `ReflectiveFlux3D` for the vector flux identity
  `reflFluxVector3D_eq`).

## Source correspondence

- `scatteringPHT.tex`, Section 4 (compiled lines 349–408):
  Proposition 4.1 (`\label{prop3}`), eq. `\eqref{SEE1}` (lines 364–385) and eq. `\eqref{REE1}`
  (lines 388–406).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real RealInnerProductSpace Topology

/-! ### 1. Single-Reflection Radiance and Reflected Moment Operators -/

/-- Single-reflection 3D characteristic radiance field under `M` planar reflective boundary
patches `Γ m` (`m : Fin M`) with outward unit normals `n m` and reflection coefficients `R`:
along a backward ray from `x` in direction `-ω`, when `z = backwardEntryPoint Ω x ω ∈ Γ m`, the
reflected radiance along `u = dirReflect (n m) ω` from `z ∈ frontier Ω` (computed with
`boundaryExitTime` and `boundaryEntryPoint`) is attenuated by `R z ω * exp(-τ(x, z))` and
added to the direct characteristic radiance `charIntensity3D Ω κ Q S x ω`. -/
def reflIntensity3D {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  charIntensity3D Ω κ Q S x ω +
    ∑ m : Fin M, (Γ m).indicator (fun z ↦
      R z ω * Real.exp (-segmentOpticalDepth κ x z) *
        (Q (boundaryEntryPoint Ω z (dirReflect (n m) ω)) (dirReflect (n m) ω) *
          Real.exp (-segmentOpticalDepth κ z
            (boundaryEntryPoint Ω z (dirReflect (n m) ω))) +
          ∫ s in Ioo (0 : ℝ) (boundaryExitTime Ω z (dirReflect (n m) ω)),
            Real.exp (-segmentOpticalDepth κ z (z - s • (dirReflect (n m) ω).1)) *
              S (z - s • (dirReflect (n m) ω).1) (dirReflect (n m) ω)))
      (backwardEntryPoint Ω x ω)

/-- Function-level unfolding lemma for `reflIntensity3D`. -/
theorem reflIntensity3D_def {M : ℕ} :
    reflIntensity3D (M := M) = fun Ω n Γ κ R Q S x ω ↦
      charIntensity3D Ω κ Q S x ω +
        ∑ m : Fin M, (Γ m).indicator (fun z ↦
          R z ω * Real.exp (-segmentOpticalDepth κ x z) *
            (Q (boundaryEntryPoint Ω z (dirReflect (n m) ω)) (dirReflect (n m) ω) *
              Real.exp (-segmentOpticalDepth κ z
                (boundaryEntryPoint Ω z (dirReflect (n m) ω))) +
              ∫ s in Ioo (0 : ℝ) (boundaryExitTime Ω z (dirReflect (n m) ω)),
                Real.exp (-segmentOpticalDepth κ z (z - s • (dirReflect (n m) ω).1)) *
                  S (z - s • (dirReflect (n m) ω).1) (dirReflect (n m) ω)))
          (backwardEntryPoint Ω x ω) := (rfl)

/-- Pointwise evaluation lemma for `reflIntensity3D`. -/
theorem reflIntensity3D_apply {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    reflIntensity3D Ω n Γ κ R Q S x ω =
      charIntensity3D Ω κ Q S x ω +
        ∑ m : Fin M, (Γ m).indicator (fun z ↦
          R z ω * Real.exp (-segmentOpticalDepth κ x z) *
            (Q (boundaryEntryPoint Ω z (dirReflect (n m) ω)) (dirReflect (n m) ω) *
              Real.exp (-segmentOpticalDepth κ z
                (boundaryEntryPoint Ω z (dirReflect (n m) ω))) +
              ∫ s in Ioo (0 : ℝ) (boundaryExitTime Ω z (dirReflect (n m) ω)),
                Real.exp (-segmentOpticalDepth κ z (z - s • (dirReflect (n m) ω).1)) *
                  S (z - s • (dirReflect (n m) ω).1) (dirReflect (n m) ω)))
          (backwardEntryPoint Ω x ω) := (rfl)

/-- When the reflective patches `Γ m` are pairwise disjoint and `backwardEntryPoint Ω x ω ∈ Γ m₀`,
`reflIntensity3D` isolates the single bounce on mirror `m₀`. -/
theorem reflIntensity3D_eq_of_mem_mirror {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {n : Fin M → UnitSphere 3} {Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3))}
    (h_disj : Pairwise (Function.onFun Disjoint Γ))
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {R Q S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {ω : UnitSphere 3} {m₀ : Fin M}
    (hmem : backwardEntryPoint Ω x ω ∈ Γ m₀) :
    reflIntensity3D Ω n Γ κ R Q S x ω =
      charIntensity3D Ω κ Q S x ω +
        R (backwardEntryPoint Ω x ω) ω *
          Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) *
          (Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m₀) ω))
            (dirReflect (n m₀) ω) *
            Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
              (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m₀) ω))) +
            ∫ s in Ioo (0 : ℝ)
              (boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m₀) ω)),
              Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
                (backwardEntryPoint Ω x ω - s • (dirReflect (n m₀) ω).1)) *
                S (backwardEntryPoint Ω x ω - s • (dirReflect (n m₀) ω).1)
                  (dirReflect (n m₀) ω)) := by
  rw [reflIntensity3D_apply]; congr 1
  rw [Finset.sum_eq_single m₀]
  · exact indicator_of_mem hmem _
  · intro m _ hm
    refine indicator_of_notMem (fun hmem_m ↦ ?_) _
    exact Set.disjoint_left.mp (h_disj hm) hmem_m hmem
  · intro hm0; exact absurd (Finset.mem_univ m₀) hm0

/-- Integrability of a finite sum of integrable functions over `sphereMeasure 3`. -/
theorem integrable_finset_sum_unitSphere {F : Type*} [NormedAddCommGroup F]
    {ι : Type*} (s : Finset ι) (f : ι → UnitSphere 3 → F)
    (hf : ∀ i ∈ s, Integrable (f i) (sphereMeasure 3)) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (sphereMeasure 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of Bochner integration over `sphereMeasure 3` for finite sums. -/
theorem integral_finset_sum_unitSphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (f : ι → UnitSphere 3 → F)
    (hf : ∀ i ∈ s, Integrable (f i) (sphereMeasure 3)) :
    ∫ ω : UnitSphere 3, ∑ i ∈ s, f i ω ∂sphereMeasure 3 =
      ∑ i ∈ s, ∫ ω : UnitSphere 3, f i ω ∂sphereMeasure 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_unitSphere s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Single-reflection boundary contribution $S^E_{\nu,2}(\mathbf{x})$ to the mean intensity
(eq. `\eqref{SEE1}`, line 370). -/
def reflBoundaryMeanIntensity2 {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ m : Fin M, (4 * Real.pi)⁻¹ *
    ∫ y in frontier Ω,
      (Γ m).indicator (fun x' ↦
        R x' (radialDir x' x) * Q y (radialDir y x') *
          (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)))
        (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2]

/-- Function-level unfolding lemma for `reflBoundaryMeanIntensity2`. -/
theorem reflBoundaryMeanIntensity2_def {M : ℕ} :
    reflBoundaryMeanIntensity2 (M := M) = fun Ω n d Γ κ R Q x ↦
      ∑ m : Fin M, (4 * Real.pi)⁻¹ *
        ∫ y in frontier Ω,
          (Γ m).indicator (fun x' ↦
            R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)))
            (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2] := (rfl)

/-- Pointwise evaluation lemma for `reflBoundaryMeanIntensity2`. -/
theorem reflBoundaryMeanIntensity2_apply {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x =
      ∑ m : Fin M, (4 * Real.pi)⁻¹ *
        ∫ y in frontier Ω,
          (Γ m).indicator (fun x' ↦
            R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)))
            (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2] := (rfl)

/-- Single-reflection volume source contribution $\bar{\mathcal{J}}[\mathcal{S}_\nu](\mathbf{x})$
to the mean intensity (eq. `\eqref{SEE1}`, line 377). -/
def reflVolumeMeanIntensity {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  volumeMeanIntensity3D Ω κ S x +
    ∑ m : Fin M, (4 * Real.pi)⁻¹ *
      ∫ y in Ω,
        (Γ m).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x'))
          (mirrorBouncePoint (n m) (d m) x y)

/-- Function-level unfolding lemma for `reflVolumeMeanIntensity`. -/
theorem reflVolumeMeanIntensity_def {M : ℕ} :
    reflVolumeMeanIntensity (M := M) = fun Ω n d Γ κ R S x ↦
      volumeMeanIntensity3D Ω κ S x +
        ∑ m : Fin M, (4 * Real.pi)⁻¹ *
          ∫ y in Ω,
            (Γ m).indicator (fun x' ↦
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
                (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
                R x' (radialDir x' x) * S y (radialDir y x'))
              (mirrorBouncePoint (n m) (d m) x y) := (rfl)

/-- Pointwise evaluation lemma for `reflVolumeMeanIntensity`. -/
theorem reflVolumeMeanIntensity_apply {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflVolumeMeanIntensity Ω n d Γ κ R S x =
      volumeMeanIntensity3D Ω κ S x +
        ∑ m : Fin M, (4 * Real.pi)⁻¹ *
          ∫ y in Ω,
            (Γ m).indicator (fun x' ↦
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
                (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
                R x' (radialDir x' x) * S y (radialDir y x'))
              (mirrorBouncePoint (n m) (d m) x y) := (rfl)

/-- Single-reflection boundary contribution $\mathbf{K}^E_{\nu,2}(\mathbf{x})$ to the radiative
flux vector (eq. `\eqref{REE1}`, line 393, using the normalized incoming direction
`radialDir x' x`). -/
def reflBoundaryFlux2 {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ m : Fin M, (4 * Real.pi)⁻¹ •
    ∫ y in frontier Ω,
      (Γ m).indicator (fun x' ↦
        (R x' (radialDir x' x) * Q y (radialDir y x') *
          (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))) •
          (radialDir x' x).1)
        (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2]

/-- Function-level unfolding lemma for `reflBoundaryFlux2`. -/
theorem reflBoundaryFlux2_def {M : ℕ} :
    reflBoundaryFlux2 (M := M) = fun Ω n d Γ κ R Q x ↦
      ∑ m : Fin M, (4 * Real.pi)⁻¹ •
        ∫ y in frontier Ω,
          (Γ m).indicator (fun x' ↦
            (R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))) •
              (radialDir x' x).1)
            (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2] := (rfl)

/-- Pointwise evaluation lemma for `reflBoundaryFlux2`. -/
theorem reflBoundaryFlux2_apply {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflBoundaryFlux2 Ω n d Γ κ R Q x =
      ∑ m : Fin M, (4 * Real.pi)⁻¹ •
        ∫ y in frontier Ω,
          (Γ m).indicator (fun x' ↦
            (R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))) •
              (radialDir x' x).1)
            (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2] := (rfl)

/-- Single-reflection volume source contribution $\bar{\mathcal{K}}[\mathcal{S}_\nu](\mathbf{x})$
to the radiative flux vector (eq. `\eqref{REE1}`, line 400, using the normalized incoming
direction `radialDir x' x`). -/
def reflVolumeFlux {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  volumeFlux3D Ω κ S x +
    ∑ m : Fin M, (4 * Real.pi)⁻¹ •
      ∫ y in Ω,
        (Γ m).indicator (fun x' ↦
          (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x')) •
            (radialDir x' x).1)
          (mirrorBouncePoint (n m) (d m) x y)

/-- Function-level unfolding lemma for `reflVolumeFlux`. -/
theorem reflVolumeFlux_def {M : ℕ} :
    reflVolumeFlux (M := M) = fun Ω n d Γ κ R S x ↦
      volumeFlux3D Ω κ S x +
        ∑ m : Fin M, (4 * Real.pi)⁻¹ •
          ∫ y in Ω,
            (Γ m).indicator (fun x' ↦
              (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
                (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
                R x' (radialDir x' x) * S y (radialDir y x')) •
                (radialDir x' x).1)
              (mirrorBouncePoint (n m) (d m) x y) := (rfl)

/-- Pointwise evaluation lemma for `reflVolumeFlux`. -/
theorem reflVolumeFlux_apply {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin M → UnitSphere 3) (d : Fin M → ℝ)
    (Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflVolumeFlux Ω n d Γ κ R S x =
      volumeFlux3D Ω κ S x +
        ∑ m : Fin M, (4 * Real.pi)⁻¹ •
          ∫ y in Ω,
            (Γ m).indicator (fun x' ↦
              (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
                (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
                R x' (radialDir x' x) * S y (radialDir y x')) •
                (radialDir x' x).1)
              (mirrorBouncePoint (n m) (d m) x y) := (rfl)

/-- When `M = 0` (no reflective boundaries), `reflIntensity3D` and all single-reflection moment
operators reduce identically to the non-reflective Proposition 1 operators. -/
theorem refl_zero_mirrors_eq (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : Fin 0 → UnitSphere 3) (d : Fin 0 → ℝ)
    (Γ : Fin 0 → Set (EuclideanSpace ℝ (Fin 3)))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R Q S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflIntensity3D Ω n Γ κ R Q S x = charIntensity3D Ω κ Q S x ∧
      reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x = 0 ∧
      reflVolumeMeanIntensity Ω n d Γ κ R S x = volumeMeanIntensity3D Ω κ S x ∧
      reflBoundaryFlux2 Ω n d Γ κ R Q x = 0 ∧
      reflVolumeFlux Ω n d Γ κ R S x = volumeFlux3D Ω κ S x := by
  refine ⟨funext fun ω ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp [reflIntensity3D_apply]
  · simp [reflBoundaryMeanIntensity2_apply]
  · simp [reflVolumeMeanIntensity_apply]
  · simp [reflBoundaryFlux2_apply]
  · simp [reflVolumeFlux_apply]

/-! ### 2. Measurability and Integrability Helpers for Proposition 2 -/

private lemma measurable_boundaryExitTime_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    Measurable fun p : closure Ω × UnitSphere 3 ↦ boundaryExitTime Ω p.1.1 p.2 := by
  refine measurable_of_Ioi fun a ↦ ?_
  change MeasurableSet {p : closure Ω × UnitSphere 3 | a < boundaryExitTime Ω p.1.1 p.2}
  by_cases ha : a < 0
  · have heq : {p : closure Ω × UnitSphere 3 | a < boundaryExitTime Ω p.1.1 p.2} = Set.univ := by
      ext p; simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      rw [boundaryExitTime_def]
      exact ha.trans_le (le_csSup (boundaryExitTime_bddAbove hΩb p.1.1 p.2)
        ⟨le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1.le)⟩)
    rw [heq]; exact isOpen_univ.measurableSet
  · push Not at ha
    have heq : {p : closure Ω × UnitSphere 3 | a < boundaryExitTime Ω p.1.1 p.2} =
        ⋃ r ∈ Ioi a, {p : closure Ω × UnitSphere 3 | p.1.1 - r • p.2.1 ∈ Ω} := by
      ext ⟨⟨z, hz⟩, u⟩; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_Ioi, exists_prop]
      refine ⟨fun hlt ↦ ?_, fun ⟨r, har, hrΩ⟩ ↦ ?_⟩
      · rw [boundaryExitTime_def] at hlt
        have hne : {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, z - t • u.1 ∈ Ω}.Nonempty :=
          ⟨0, le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1.le)⟩
        obtain ⟨s, hs, has⟩ := exists_lt_of_lt_csSup hne hlt
        refine ⟨(a + s) / 2, by linarith, hs.2 _ ⟨by linarith, by linarith⟩⟩
      · have hr0 : 0 < r := ha.trans_lt har
        rw [boundaryExitTime_def]
        refine har.trans_le (le_csSup (boundaryExitTime_bddAbove hΩb z u) ⟨hr0.le, fun τ hτ ↦ ?_⟩)
        set α : ℝ := τ / r
        have hα0 : 0 < α := div_pos hτ.1 hr0
        have hα1 : 0 < 1 - α := sub_pos.mpr ((div_lt_one hr0).mpr hτ.2)
        have hpt : z - τ • u.1 = (1 - α) • z + α • (z - r • u.1) := by
          dsimp only [α]; rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hr0.ne']
          module
        rw [hpt, ← hΩo.interior_eq]
        exact hΩ.combo_closure_interior_mem_interior hz (by rwa [hΩo.interior_eq])
          hα1.le hα0 (by ring)
    rw [heq]
    refine (isOpen_biUnion fun r _ ↦ hΩo.preimage ?_).measurableSet
    have h2 : Continuous fun p : closure Ω × UnitSphere 3 ↦ r • p.2.1 :=
      (continuous_const : Continuous fun _ : closure Ω × UnitSphere 3 ↦ r).smul
        (continuous_subtype_val.comp continuous_snd)
    exact (continuous_subtype_val.comp continuous_fst).sub h2

private lemma boundaryEntryPoint_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩb : Bornology.IsBounded Ω) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ closure Ω)
    (u : UnitSphere 3) : boundaryEntryPoint Ω z u ∈ closure Ω := by
  set T := boundaryExitTime Ω z u
  have hT_nn : 0 ≤ T := by
    dsimp only [T]; rw [boundaryExitTime_def]
    exact le_csSup (boundaryExitTime_bddAbove hΩb z u)
      ⟨le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1.le)⟩
  rcases eq_or_lt_of_le hT_nn with h0 | hpos
  · rw [boundaryEntryPoint_def]; change z - T • u.1 ∈ closure Ω; rw [← h0, zero_smul, sub_zero]
    exact hz
  · refine mem_closure_iff_seq_limit.mpr ⟨fun m : ℕ ↦
        z - ((1 - 1 / ((m : ℝ) + 2)) * T) • u.1, fun m ↦ ?_, ?_⟩
    · have hn : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      exact sub_smul_mem_of_mem_Ioo_boundaryExitTime (mul_pos hn hpos)
        (by nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])
    · have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2
          tendsto_natCast_atTop_atTop))
      have hlim : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) * T) atTop (𝓝 T) := by
        simpa [one_div] using hsub.mul_const T
      rw [boundaryEntryPoint_def]
      exact tendsto_const_nhds.sub (hlim.smul_const u.1)

private lemma integrable_convex_sphere_Ioo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf : IntegrableOn f Ω) :
    Integrable (fun ω : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω), (s ^ 2) • f (x - s • ω.1))
      (sphereMeasure 3) := by
  have hint : Integrable (Ω.indicator f) volume := hf.integrable_indicator hΩo.measurableSet
  have hint' : Integrable (fun u ↦ Ω.indicator f (x - u)) volume := by
    simpa [sub_eq_add_neg] using (hint.comp_add_left x).comp_neg
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (fun u ↦ Ω.indicator f (x - u)) hint').1.integral_prod_left
  rw [finrank_euclideanSpace_fin, ← sphereMeasure_def] at hprod
  refine hprod.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [TauCeti.integral_volumeIoiPow (3 - 1) fun s ↦ Ω.indicator f (x - s • ω.1)]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ), s ^ (3 - 1) • Ω.indicator f (x - s • ω.1) =
      (Iio (backwardExitTime Ω x ω)).indicator (fun s ↦ (s ^ 2) • f (x - s • ω.1)) s := by
    intro s (hs : 0 < s)
    by_cases hlt : s < backwardExitTime Ω x ω
    · rw [indicator_of_mem (mem_Iio.mpr hlt),
        indicator_of_mem (sub_smul_mem_of_lt_backwardExitTime hs.le hlt)]
    · rw [indicator_of_notMem (mem_Iio.not.mpr hlt),
        indicator_of_notMem (sub_smul_notMem_of_ge_backwardExitTime hΩ hΩo hΩb hx (not_lt.mp hlt)),
        smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

private lemma radialDir_sub_smul_eq (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3)
    {s : ℝ} (hs : 0 < s) : radialDir (x - s • ω.1) x = ω := by
  refine Subtype.ext ?_
  have hne : x ≠ x - s • ω.1 := by
    intro heq
    have h0 : s • ω.1 = 0 := by rw [← sub_self x]; nth_rw 2 [heq]; abel
    have h1 := congrArg norm h0
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hs.le, norm_zero] at h1
    exact hs.ne' h1
  rw [coe_radialDir_of_ne hne, sub_sub_cancel, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
    Real.norm_of_nonneg hs.le, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- Spherical integrability of the direct characteristic radiance `charIntensity3D` over
`sphereMeasure 3`. -/
theorem integrable_charIntensity3D {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : Continuous κ)
    {Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hQ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
      S y (radialDir y x)) Ω) :
    Integrable (charIntensity3D Ω κ Q S x) (sphereMeasure 3) := by
  have hbdy_cont : Continuous fun ω : UnitSphere 3 ↦
      Q (backwardEntryPoint Ω x ω) ω *
        Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) := by
    have hbp := continuous_backwardEntryPoint hΩ hΩo hΩb hx
    exact (hQ.comp (hbp.prodMk continuous_id)).mul
      (Real.continuous_exp.comp
        ((jointly_continuous_segmentOpticalDepth hκ).comp (continuous_const.prodMk hbp)).neg)
  have hvol := integrable_convex_sphere_Ioo hΩ hΩo hΩb hx hS
  have hvol_eq : (fun ω : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
        Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω) =
      fun ω : UnitSphere 3 ↦
        ∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
          (s ^ (2 : ℕ)) * (Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) /
            ‖(x - s • ω.1) - x‖ ^ (2 : ℕ) * S (x - s • ω.1) (radialDir (x - s • ω.1) x)) := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
      Real.norm_of_nonneg hs.1.le, radialDir_sub_smul_eq x ω hs.1]
    field_simp [hs.1.ne']
  have hchar_eq : charIntensity3D Ω κ Q S x = fun ω ↦
      (Q (backwardEntryPoint Ω x ω) ω *
        Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω))) +
      (∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω),
        Real.exp (-segmentOpticalDepth κ x (x - s • ω.1)) * S (x - s • ω.1) ω) :=
    funext (charIntensity3D_apply Ω κ Q S x)
  rw [hchar_eq]
  exact (hbdy_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
    (hvol_eq ▸ hvol)

/-- Spherical integrability of the single-reflection boundary contribution on a mirror
patch `Γ₀`. -/
theorem integrable_mirror_bdry_piece {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))} (hΓ₀_meas : MeasurableSet Γ₀)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2) :
    Integrable (fun ω : UnitSphere 3 ↦
      {ω' : UnitSphere 3 | backwardEntryPoint Ω x ω' ∈ Γ₀}.indicator
        (fun ω' ↦ R (backwardEntryPoint Ω x ω') ω' *
          Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω')) *
          (Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω') (dirReflect n₀ ω'))
            (dirReflect n₀ ω') *
            Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω')
              (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω') (dirReflect n₀ ω')))))
        ω) (sphereMeasure 3) := by
  have hbp1 := continuous_backwardEntryPoint hΩ hΩo hΩb hx
  have hD : MeasurableSet {ω' : UnitSphere 3 | backwardEntryPoint Ω x ω' ∈ Γ₀} :=
    hbp1.measurable hΓ₀_meas
  have hdir_cont : Continuous (dirReflect n₀) := continuous_dirReflect n₀
  have hbp1_cl : Measurable fun ω : UnitSphere 3 ↦
      (⟨backwardEntryPoint Ω x ω,
        (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω).1⟩ : closure Ω) :=
    (hbp1.subtype_mk _).measurable
  have hbp2_m : Measurable fun ω : UnitSphere 3 ↦
      boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) := by
    have heq : (fun ω : UnitSphere 3 ↦
        boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω)) =
        fun ω ↦ backwardEntryPoint Ω x ω -
          boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) •
            (dirReflect n₀ ω).1 := funext fun _ ↦ boundaryEntryPoint_def _ _ _
    rw [heq]
    have ht_m : Measurable fun ω : UnitSphere 3 ↦
        boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) :=
      Measurable.comp (measurable_boundaryExitTime_on_closure hΩ hΩo hΩb)
        (Measurable.prodMk hbp1_cl hdir_cont.measurable)
    exact Measurable.sub hbp1.measurable
      (Measurable.smul (f := fun ω : UnitSphere 3 ↦
          boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
        (g := fun ω : UnitSphere 3 ↦ (dirReflect n₀ ω).1)
        ht_m (Measurable.comp measurable_subtype_coe hdir_cont.measurable))
  have hseg_m : Measurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        segmentOpticalDepth κ p.1 p.2) :=
    (jointly_continuous_segmentOpticalDepth hκ).measurable
  let segFn : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ segmentOpticalDepth κ p.1 p.2
  have hg_m : Measurable fun ω' : UnitSphere 3 ↦
      R (backwardEntryPoint Ω x ω') ω' *
        Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω')) *
        (Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω') (dirReflect n₀ ω'))
          (dirReflect n₀ ω') *
          Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω')
            (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω') (dirReflect n₀ ω')))) := by
    have h1 := Measurable.comp (g := fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
      hR.measurable (Measurable.prodMk hbp1.measurable measurable_id)
    have h2 : Measurable fun ω' : UnitSphere 3 ↦
        Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω')) :=
      Real.continuous_exp.measurable.comp
        (continuous_neg.measurable.comp
          (Measurable.comp (g := segFn) hseg_m
            (Measurable.prodMk (measurable_const (a := x)) hbp1.measurable)))
    have h3 := Measurable.comp (g := fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
      hQ.measurable (Measurable.prodMk hbp2_m hdir_cont.measurable)
    have h4 : Measurable fun ω' : UnitSphere 3 ↦
        Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω')
          (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω') (dirReflect n₀ ω'))) :=
      Real.continuous_exp.measurable.comp
        (continuous_neg.measurable.comp
          (Measurable.comp (g := segFn) hseg_m (Measurable.prodMk hbp1.measurable hbp2_m)))
    exact Measurable.mul (Measurable.mul h1 h2) (Measurable.mul h3 h4)
  have hcomp1 : IsCompact (closure Ω ×ˢ (Set.univ : Set (UnitSphere 3))) :=
    hΩb.isCompact_closure.prod isCompact_univ
  have hcomp2 : IsCompact (closure Ω ×ˢ closure Ω) :=
    hΩb.isCompact_closure.prod hΩb.isCompact_closure
  obtain ⟨MR, hMR⟩ := hcomp1.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨MQ, hMQ⟩ := hcomp1.exists_bound_of_continuousOn hQ.continuousOn
  have hexp1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-segmentOpticalDepth κ x p) :=
    Real.continuous_exp.comp
      ((jointly_continuous_segmentOpticalDepth hκ).comp (continuous_const.prodMk continuous_id)).neg
  have hexp2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-segmentOpticalDepth κ p.1 p.2) :=
    Real.continuous_exp.comp (jointly_continuous_segmentOpticalDepth hκ).neg
  obtain ⟨ME1, hME1⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hexp1.continuousOn
  obtain ⟨ME2, hME2⟩ := hcomp2.exists_bound_of_continuousOn hexp2.continuousOn
  let M_b : ℝ := max MR 0 * max ME1 0 * (max MQ 0 * max ME2 0)
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (hg_m.indicator hD)) M_b
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hmem : ω ∈ {ω' : UnitSphere 3 | backwardEntryPoint Ω x ω' ∈ Γ₀}
  · rw [indicator_of_mem hmem]
    have hx'cl : backwardEntryPoint Ω x ω ∈ closure Ω :=
      (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω).1
    have hycl : boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω) ∈ closure Ω :=
      boundaryEntryPoint_mem_closure_of_mem_closure hΩb hx'cl (dirReflect n₀ ω)
    rw [norm_mul, norm_mul, norm_mul]
    refine mul_le_mul
      (mul_le_mul ((hMR (backwardEntryPoint Ω x ω, ω) ⟨hx'cl, mem_univ _⟩).trans (le_max_left _ _))
        ((hME1 _ hx'cl).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (mul_le_mul ((hMQ (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω),
          dirReflect n₀ ω) ⟨hycl, mem_univ _⟩).trans (le_max_left _ _))
        ((hME2 (backwardEntryPoint Ω x ω,
          boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
          ⟨hx'cl, hycl⟩).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  · rw [indicator_of_notMem hmem, norm_zero]; positivity

/-- Spherical integrability of the single-reflection volume contribution on a mirror patch `Γ₀`. -/
theorem integrable_mirror_vol_piece {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ₀_sub : Γ₀ ⊆ frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ = d₀})
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀))
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (h_refl : ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ₀ →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect n₀ ω))
    (hint_vol : IntegrableOn (fun y ↦ (Γ₀).indicator (fun x' ↦
      Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x'))
      (mirrorBouncePoint n₀ d₀ x y)) (unfoldedDomain Ω n₀ d₀)) :
    Integrable (fun ω : UnitSphere 3 ↦
      {ω' : UnitSphere 3 | backwardEntryPoint Ω x ω' ∈ Γ₀}.indicator
        (fun ω' ↦ R (backwardEntryPoint Ω x ω') ω' *
          Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω')) *
          ∫ u in Ioo (0 : ℝ) (boundaryExitTime Ω (backwardEntryPoint Ω x ω') (dirReflect n₀ ω')),
            Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω')
              (backwardEntryPoint Ω x ω' - u • (dirReflect n₀ ω').1)) *
            S (backwardEntryPoint Ω x ω' - u • (dirReflect n₀ ω').1) (dirReflect n₀ ω'))
        ω) (sphereMeasure 3) := by
  let g_vol : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    (Γ₀).indicator (fun x' ↦
      Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x'))
      (mirrorBouncePoint n₀ d₀ x y)
  have hpolar := integrable_convex_sphere_Ioo hW (isOpen_unfoldedDomain Ω n₀ d₀)
    (isBounded_unfoldedDomain hΩb n₀ d₀) (mem_unfoldedDomain_mirrorReflect hΩo n₀ d₀ hx)
    (hint_vol.indicator hΩo.measurableSet)
  let me : UnitSphere 3 ≃ᵐ UnitSphere 3 :=
    { toEquiv := (dirReflect_involutive n₀).toPerm
      measurable_toFun := (measurePreserving_dirReflect n₀).measurable
      measurable_invFun := (measurePreserving_dirReflect n₀).measurable }
  have hcomp : Integrable ((fun ω' : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime (unfoldedDomain Ω n₀ d₀)
        (mirrorReflect n₀ d₀ x) ω'),
        (s ^ (2 : ℕ)) • Ω.indicator g_vol
          (mirrorReflect n₀ d₀ x - s • ω'.1)) ∘ dirReflect n₀) (sphereMeasure 3) ↔
      Integrable (fun ω' : UnitSphere 3 ↦
        ∫ s in Ioo (0 : ℝ) (backwardExitTime (unfoldedDomain Ω n₀ d₀)
          (mirrorReflect n₀ d₀ x) ω'),
          (s ^ (2 : ℕ)) • Ω.indicator g_vol
            (mirrorReflect n₀ d₀ x - s • ω'.1)) (sphereMeasure 3) :=
    (measurePreserving_dirReflect n₀).integrable_comp_emb me.measurableEmbedding
  have hint_refl : Integrable (fun ω : UnitSphere 3 ↦
      ∫ s in Ioo (0 : ℝ) (backwardExitTime (unfoldedDomain Ω n₀ d₀)
        (mirrorReflect n₀ d₀ x) (dirReflect n₀ ω)),
        (s ^ (2 : ℕ)) * Ω.indicator g_vol
          (mirrorReflect n₀ d₀ x - s • (dirReflect n₀ ω).1)) (sphereMeasure 3) := by
    simpa only [Function.comp_def, smul_eq_mul] using hcomp.mpr hpolar
  refine hint_refl.congr (ae_of_all _ fun ω ↦ ?_)
  set ω' := dirReflect n₀ ω
  have hω'_eq : dirReflect n₀ ω' = ω := dirReflect_involutive n₀ ω
  dsimp only
  by_cases hω : ω ∈ {ω' : UnitSphere 3 | backwardEntryPoint Ω x ω' ∈ Γ₀}
  · rw [indicator_of_mem hω]
    obtain ⟨hT_W, h_not_Ω, h_in_Ω⟩ :=
      mirror_ray_unfolding hΩ hΩo hΩb hΓ₀_sub hx hΩ_lt hW hω (h_refl ω hω)
    set x' := backwardEntryPoint Ω x ω; set s₁ := backwardExitTime Ω x ω
    set s₂ := boundaryExitTime Ω x' ω'
    have hs₁ : 0 < s₁ := backwardExitTime_pos hΩo hΩb hx ω
    have hs₂ : 0 < s₂ := h_refl ω hω
    let f_s : ℝ → ℝ := fun s ↦ (s ^ (2 : ℕ)) * Ω.indicator g_vol (mirrorReflect n₀ d₀ x - s • ω'.1)
    have hf_zero : ∀ s ∈ Ioo (0 : ℝ) s₁, f_s s = 0 := fun s hs ↦ by
      dsimp only [f_s, ω']; rw [Ω.indicator_of_notMem (h_not_Ω s hs), mul_zero]
    have hsplit : ∫ s in Ioo (0 : ℝ) (s₁ + s₂), f_s s =
        (∫ s in Ioo (0 : ℝ) s₁, f_s s) + ∫ s in Ioo s₁ (s₁ + s₂), f_s s := by
      have hunion : Ioo (0 : ℝ) s₁ ∪ Icc s₁ s₁ ∪ Ioo s₁ (s₁ + s₂) = Ioo (0 : ℝ) (s₁ + s₂) := by
        ext s; simp only [mem_union, mem_Ioo, mem_Icc]; constructor
        · rintro ((⟨h1, _⟩ | ⟨h1a, h1b⟩) | ⟨_, h2⟩) <;> refine ⟨?_, ?_⟩ <;> linarith
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy s s₁ with h | rfl | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · exact Or.inl (Or.inr ⟨le_rfl, le_rfl⟩)
          · exact Or.inr ⟨h, h2⟩
      have hdisj1 : Disjoint (Ioo (0 : ℝ) s₁) (Icc s₁ s₁) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
      have hdisj2 : Disjoint (Ioo (0 : ℝ) s₁ ∪ Icc s₁ s₁) (Ioo s₁ (s₁ + s₂)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases h1 with h1 | h1 <;> linarith [h1.2, h2.1]
      have hnull_pt : volume (Icc s₁ s₁) = 0 := by simp
      by_cases hint_s : IntegrableOn f_s (Ioo (0 : ℝ) (s₁ + s₂))
      · rw [← hunion, setIntegral_union hdisj2 measurableSet_Ioo
          (hint_s.mono_set (hunion ▸ subset_union_left))
          (hint_s.mono_set (hunion ▸ subset_union_right)),
          setIntegral_union hdisj1 measurableSet_Icc
          (hint_s.mono_set (hunion ▸ subset_union_left.trans' subset_union_left))
          (hint_s.mono_set (hunion ▸ subset_union_left.trans' subset_union_right)),
          setIntegral_measure_zero f_s hnull_pt, add_zero]
      · have hnot_r : ¬ IntegrableOn f_s (Ioo s₁ (s₁ + s₂)) := by
          intro hr
          have hl : IntegrableOn f_s (Ioo (0 : ℝ) s₁) :=
            (integrableOn_const (by simp) :
              IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (0 : ℝ) s₁)).congr_fun
              (fun s hs ↦ (hf_zero s hs).symm) measurableSet_Ioo
          have hpt : IntegrableOn f_s (Icc s₁ s₁) :=
            IntegrableOn.of_measure_zero hnull_pt
          exact hint_s (hunion ▸ (hl.union hpt).union hr)
        rw [integral_undef hint_s, integral_undef hnot_r,
          setIntegral_eq_zero_of_forall_eq_zero hf_zero, add_zero]
    rw [hT_W, hsplit]
    have hzero1 : ∫ s in Ioo (0 : ℝ) s₁, f_s s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hf_zero
    rw [hzero1, zero_add]
    have hshift : ∫ s in Ioo s₁ (s₁ + s₂), f_s s = ∫ u in Ioo (0 : ℝ) s₂, f_s (s₁ + u) := by
      have h1 := intervalIntegral.integral_comp_add_left (f := f_s) (a := 0) (b := s₂) s₁
      rw [add_zero, intervalIntegral.integral_of_le hs₂.le,
        intervalIntegral.integral_of_le (by linarith : s₁ ≤ s₁ + s₂),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h1
      exact h1.symm
    rw [hshift, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    obtain ⟨hpt, huΩ, hbp⟩ := h_in_Ω u hu
    have hdir1 : radialDir x' x = ω := radialDir_backwardEntryPoint_eq hΩ hΩo hΩb hx ω
    have hdir2 : radialDir (x' - u • ω'.1) x' = ω' := Subtype.ext (by
      have hne : x' - u • ω'.1 ≠ x' := fun h ↦ by
        rw [sub_eq_self, smul_eq_zero] at h
        rcases h with rfl | h0
        · exact lt_irrefl 0 hu.1
        · have hn := mem_sphere_zero_iff_norm.mp ω'.2; rw [h0, norm_zero] at hn; norm_num at hn
      rw [coe_radialDir_of_ne hne.symm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hu.1.le,
        mem_sphere_zero_iff_norm.mp ω'.2, mul_one, smul_smul, inv_mul_cancel₀ hu.1.ne', one_smul])
    have hlen : ‖x - x'‖ + ‖x' - (x' - u • ω'.1)‖ = s₁ + u := by
      rw [norm_sub_backwardEntryPoint hΩo hΩb hx ω, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg hu.1.le, mem_sphere_zero_iff_norm.mp ω'.2, mul_one]
    dsimp only [f_s]
    rw [hpt, Ω.indicator_of_mem huΩ]; dsimp only [g_vol]
    rw [hbp, Γ₀.indicator_of_mem hω, hlen, hdir1, hdir2, neg_add_rev, Real.exp_add]
    change (s₁ + u) ^ (2 : ℕ) *
        (Real.exp (-segmentOpticalDepth κ x' (x' - u • ω'.1)) *
          Real.exp (-segmentOpticalDepth κ x x') / (s₁ + u) ^ (2 : ℕ) *
          R x' ω * S (x' - u • ω'.1) ω') =
      R x' ω * Real.exp (-segmentOpticalDepth κ x x') *
        (Real.exp (-segmentOpticalDepth κ x' (x' - u • ω'.1)) * S (x' - u • ω'.1) ω')
    have hne : s₁ + u ≠ 0 := (add_pos hs₁ hu.1).ne'
    field_simp [hne]
  · rw [indicator_of_notMem hω]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    by_cases hzΩ : mirrorReflect n₀ d₀ x - s • ω'.1 ∈ Ω
    · have hnb : mirrorBouncePoint n₀ d₀ x (mirrorReflect n₀ d₀ x - s • ω'.1) ∉ Γ₀ := by
        intro hb
        set z := mirrorReflect n₀ d₀ x - s • ω'.1
        obtain ⟨t, ht, hseg⟩ := mirrorBouncePoint_mem_segment (hΩ_lt x hx) (hΩ_lt z hzΩ)
        have h1 : z - mirrorReflect n₀ d₀ x = (-s) • ω'.1 := by rw [sub_sub_cancel_left, neg_smul]
        have hxb : mirrorBouncePoint n₀ d₀ x z = mirrorReflect n₀ d₀ x - (t * s) • ω'.1 := by
          rw [hseg, h1, smul_smul]; ring_nf; module
        have hrefl_pt : mirrorBouncePoint n₀ d₀ x z = x - (t * s) • ω.1 := by
          have h2 := congr_arg (mirrorReflect n₀ d₀) hxb
          rw [mirrorReflect_mirrorBouncePoint (hΩ_lt x hx) (hΩ_lt z hzΩ)] at h2
          have h3 : mirrorReflect n₀ d₀ (mirrorReflect n₀ d₀ x - (t * s) • ω'.1) =
              x - (t * s) • ω.1 := by
            rw [mirrorReflect_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
              inner_mirrorReflect, mirrorReflect_def, coe_dirReflect,
              inner_sub_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n₀.2, one_pow]
            module
          rw [h2, h3]
        have hdir : radialDir (mirrorBouncePoint n₀ d₀ x z) x = ω := by
          refine Subtype.ext ?_
          have hts : 0 < t * s := mul_pos ht.1 hs.1
          have hne : mirrorBouncePoint n₀ d₀ x z ≠ x := fun h ↦ by
            have hf := (hΓ₀_sub hb).1.2; rw [hΩo.interior_eq, h] at hf; exact hf hx
          have hdiff : x - mirrorBouncePoint n₀ d₀ x z = (t * s) • ω.1 := by
            rw [hrefl_pt, sub_sub_cancel]
          have hnorm : ‖x - mirrorBouncePoint n₀ d₀ x z‖ = t * s := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg hts.le, mem_sphere_zero_iff_norm.mp ω.2,
              mul_one]
          rw [coe_radialDir_of_ne hne.symm, hnorm, hdiff, smul_smul, inv_mul_cancel₀ hts.ne',
            one_smul]
        have hbp := backwardEntryPoint_radialDir_eq hΩ hΩo hΩb hx (hΓ₀_sub hb).1
        rw [hdir] at hbp
        exact hω (show backwardEntryPoint Ω x ω ∈ Γ₀ by rwa [hbp])
      rw [Ω.indicator_of_mem hzΩ]; dsimp only [g_vol]; rw [Γ₀.indicator_of_notMem hnb, mul_zero]
    · rw [Ω.indicator_of_notMem hzΩ, mul_zero]

/-- **Proposition 2 (`\label{prop3}`, eq. `\eqref{SEE1}`)**: under single-reflection boundary
conditions on `M` planar mirror patches `Γ m`, the 3D mean intensity of `reflIntensity3D`
decomposes into the direct boundary inflow flux `boundaryMeanIntensity3D`, the single-reflection
boundary inflow flux `reflBoundaryMeanIntensity2`, and the direct-plus-reflected volume source
integral `reflVolumeMeanIntensity`. -/
theorem reflMeanIntensity3D_eq {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    {n : Fin M → UnitSphere 3} {d : Fin M → ℝ}
    {Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ_sub : ∀ m, Γ m ⊆ frontier Ω ∩ {z | ⟪z, (n m).1⟫_ℝ = d m})
    (hΓ_meas : ∀ m, MeasurableSet (Γ m))
    (hΩ_lt : ∀ m, ∀ z ∈ Ω, ⟪z, (n m).1⟫_ℝ < d m)
    (hW : ∀ m, Convex ℝ (unfoldedDomain Ω (n m) (d m)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS_direct : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
      S y (radialDir y x)) Ω)
    (h_refl : ∀ m : Fin M, ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ m →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))
    (hS_refl : ∀ m : Fin M, IntegrableOn (fun y ↦ (Γ m).indicator (fun x' ↦
      Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x'))
      (mirrorBouncePoint (n m) (d m) x y)) (unfoldedDomain Ω (n m) (d m)))
    (hS_ray : ∀ m : Fin M, ∀ ω' : UnitSphere 3,
      IntervalIntegrable (fun s ↦ (s ^ (2 : ℕ)) * Ω.indicator (fun y ↦
        (Γ m).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x'))
          (mirrorBouncePoint (n m) (d m) x y)) (mirrorReflect (n m) (d m) x - s • ω'.1))
        volume 0
          (backwardExitTime (unfoldedDomain Ω (n m) (d m)) (mirrorReflect (n m) (d m) x) ω')) :
    meanIntensity3D (reflIntensity3D Ω n Γ κ R Q S x) =
      boundaryMeanIntensity3D Ω κ Q x +
        reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x +
        reflVolumeMeanIntensity Ω n d Γ κ R S x := by
  let D : Fin M → Set (UnitSphere 3) := fun m ↦ {ω | backwardEntryPoint Ω x ω ∈ Γ m}
  have hD_meas : ∀ m, MeasurableSet (D m) := fun m ↦
    (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable (hΓ_meas m)
  let g_bdy : Fin M → UnitSphere 3 → ℝ := fun m ω ↦
    R (backwardEntryPoint Ω x ω) ω *
      Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) *
      (Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))
        (dirReflect (n m) ω) *
        Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
          (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))))
  let g_vol : Fin M → UnitSphere 3 → ℝ := fun m ω ↦
    R (backwardEntryPoint Ω x ω) ω *
      Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) *
      ∫ u in Ioo (0 : ℝ) (boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω)),
        Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
          (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1)) *
        S (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1) (dirReflect (n m) ω)
  have hbdy_int : ∀ m, Integrable (fun ω ↦ (D m).indicator (g_bdy m) ω) (sphereMeasure 3) :=
    fun m ↦ integrable_mirror_bdry_piece hΩ hΩo hΩb hx (hΓ_meas m) hκ hR hQ
  have hvol_int : ∀ m, Integrable (fun ω ↦ (D m).indicator (g_vol m) ω) (sphereMeasure 3) :=
    fun m ↦ integrable_mirror_vol_piece hΩ hΩo hΩb hx (hΓ_sub m) (hΩ_lt m) (hW m) κ R S
      (h_refl m) (hS_refl m)
  have hdir_int : Integrable (charIntensity3D Ω κ Q S x) (sphereMeasure 3) :=
    integrable_charIntensity3D hΩ hΩo hΩb hx hκ hQ hS_direct
  have h_pt : reflIntensity3D Ω n Γ κ R Q S x = fun ω ↦
      charIntensity3D Ω κ Q S x ω +
        ∑ m : Fin M, ((D m).indicator (g_bdy m) ω + (D m).indicator (g_vol m) ω) := by
    funext ω; rw [reflIntensity3D_apply]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmem : backwardEntryPoint Ω x ω ∈ Γ m
    · have hmemD : ω ∈ D m := hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmemD, indicator_of_mem hmemD]
      dsimp only [g_bdy, g_vol]; ring
    · have hmemD : ω ∉ D m := hmem
      simp [hmem, hmemD]
  let f_sum : Fin M → UnitSphere 3 → ℝ :=
    fun m ω ↦ (D m).indicator (g_bdy m) ω + (D m).indicator (g_vol m) ω
  have hf_sum_int : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (f_sum m) (sphereMeasure 3) := fun m _ ↦ (hbdy_int m).add (hvol_int m)
  rw [meanIntensity3D_apply, h_pt,
    integral_add hdir_int (integrable_finset_sum_unitSphere Finset.univ f_sum hf_sum_int),
    integral_finset_sum_unitSphere Finset.univ f_sum hf_sum_int]
  dsimp only [f_sum]
  simp_rw [integral_add (hbdy_int _) (hvol_int _), integral_indicator (hD_meas _)]
  have h_direct := meanIntensity3D_charIntensity3D_eq hΩ hΩo hΩb hx hκ.continuousOn hQ.continuousOn
    hS_direct
  rw [meanIntensity3D_apply] at h_direct
  rw [mul_add, h_direct, reflBoundaryMeanIntensity2_apply, reflVolumeMeanIntensity_apply]
  have h_bdy_m : ∀ m : Fin M,
      (4 * Real.pi)⁻¹ * ∫ ω in D m, g_bdy m ω ∂sphereMeasure 3 =
        (4 * Real.pi)⁻¹ * ∫ y in frontier Ω,
          (Γ m).indicator (fun x' ↦
            R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)))
            (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2] := by
    intro m; congr 1
    have h1 := integral_mirror_bdry_eq hΩ hΩo hΩb hx (hΓ_sub m) (hΓ_meas m) (hΩ_lt m) (hW m)
      hκ hR hQ (ψ := fun _ ↦ (1 : ℝ)) continuous_const (h_refl m)
    have h_lhs : ∫ ω in D m, g_bdy m ω ∂sphereMeasure 3 =
        ∫ ω in D m, R (backwardEntryPoint Ω x ω) ω *
          Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))
            (dirReflect (n m) ω) *
          Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
            segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
              (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω)))) *
          1 ∂sphereMeasure 3 := by
      refine setIntegral_congr_fun (hD_meas m) fun ω _ ↦ ?_
      dsimp only [g_bdy]; rw [mul_one, neg_add_rev, Real.exp_add]; ring
    rw [h_lhs, h1]
    refine setIntegral_congr_fun measurableSet_frontier fun y _ ↦ ?_
    by_cases hmem : mirrorBouncePoint (n m) (d m) x y ∈ Γ m
    · simp [hmem]
    · simp [hmem]
  have h_vol_m : ∀ m : Fin M,
      (4 * Real.pi)⁻¹ * ∫ ω in D m, g_vol m ω ∂sphereMeasure 3 =
        (4 * Real.pi)⁻¹ * ∫ y in Ω,
          (Γ m).indicator (fun x' ↦
            Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
              (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
              R x' (radialDir x' x) * S y (radialDir y x'))
            (mirrorBouncePoint (n m) (d m) x y) := by
    intro m; congr 1
    have h1 := integral_mirror_volume_smul (F := ℝ) hΩ hΩo hΩb hx (hΓ_sub m) (hΓ_meas m)
      (hΩ_lt m) (hW m) κ R S (fun _ ↦ (1 : ℝ)) (h_refl m)
      (by simpa only [smul_eq_mul, mul_one] using hS_refl m)
      (by intro ω'; simpa only [smul_eq_mul, mul_one] using hS_ray m ω')
    have h_lhs : ∫ ω in D m, g_vol m ω ∂sphereMeasure 3 =
        ∫ ω in D m, (R (backwardEntryPoint Ω x ω) ω *
          ∫ u in Ioo (0 : ℝ) (boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω)),
            Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
              segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
                (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1))) *
            S (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1) (dirReflect (n m) ω)) •
          (1 : ℝ) ∂sphereMeasure 3 := by
      refine setIntegral_congr_fun (hD_meas m) fun ω _ ↦ ?_
      dsimp only [g_vol, smul_eq_mul]; rw [mul_one, mul_assoc, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [neg_add_rev, Real.exp_add, mul_comm (Real.exp (-segmentOpticalDepth κ _ _))]; ring
    rw [h_lhs, h1]
    refine setIntegral_congr_fun hΩo.measurableSet fun y _ ↦ ?_
    by_cases hmem : mirrorBouncePoint (n m) (d m) x y ∈ Γ m
    · simp [hmem]
    · simp [hmem]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦ by rw [mul_add, h_bdy_m m, h_vol_m m],
    Finset.sum_add_distrib]
  abel

end Papers.arxiv_2306_05833
