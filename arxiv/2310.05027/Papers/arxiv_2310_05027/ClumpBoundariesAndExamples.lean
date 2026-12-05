module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Ostanin, Vasileios Angelidakis, Timo
   Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart, "Rigid Clumps in the MercuryDPM
   Particle Dynamics Code", arXiv:2310.05027, https://arxiv.org/abs/2310.05027. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerEquations
public import PaperLib.Dynamics.RigidBody.EulerHaar
public import Papers.arxiv_2310_05027.ClumpPebbles

import Mathlib.Topology.Order.LocalExtr

/-!
# Rigid Clumps: Periodic Boundaries, Random Orientations, and Analytical Benchmarks

Formalization of the periodic-boundary minimum-image convention, Haar-uniform orientation
sampling, and analytical validation benchmarks in Ostanin, Angelidakis, Plath, Pourandi, Thornton,
and Weinhart, *Rigid Clumps in the MercuryDPM Particle Dynamics Code* (`arXiv:2310.05027v1`):

1. **Periodic boundary minimum-image convention (Section 3.7)**: coordinate and 3D vector
   minimum-image displacements `minImageCoord` and `minImageVec`, membership in
   `[-L_k / 2, L_k / 2)`, exact invariance under integer lattice shifts, recovery of Euclidean
   differences inside the central cell, and lattice invariance of clump torque summation
   `clumpPeriodicTorque` under periodic boundary crossings of both the clump center and
   individual pebbles.
2. **Haar-uniform random orientations and non-overlapping placement (Section 3.8)**: proper
   $Z$–$Y$–$Z$ random clump rotation
   `randomClumpRotation α p φ = Dynamics.eulerZYZ φ (Real.arccos p) α`, pushforward to normalized
   Haar probability measure on `SO(3)` via
   `Matrix.SpecialOrthogonalGroup.map_eulerZYZSO_uniformMeasure` and
   `ProbabilityTheory.HasLaw.eulerZYZSO_of_indep`, rigid clump transformation `rigidTransformClump`
   preserving mass, inter-pebble distances, and `PairwiseDisjointBalls`, and multi-clump
   non-overlap predicate `NonOverlappingClumps`.
3. **Analytical benchmarks (Section 4)**:
   - *Energy equipartition ratios (Sections 4.2 and 4.6)*: `IsEquipartitioned`, ratio
     `E_rot / E_trans = d_rot / d_trans`, and specializations to `(1, 1)` (ratio `1`),
     `(2, 1)` (ratio `1 / 2`), and `(3, 3)` (ratio `1`).
   - *Dzhanibekov intermediate-axis instability (Section 4.3)*: concrete 4-pebble asymmetric
     T-bar clump `tBarClump` with `0 < I₀ < I₁ < I₂`, conservation of rotational kinetic energy
     and angular momentum norm, stationary equilibrium along the intermediate principal axis, and
     the homoclinic `sech`/`tanh` separatrix flip trajectory exhibiting sign reversal of `Ω₁`.
   - *Gömböc static equilibria vs finite-pebble approximation (Section 4.4)*: support height
     function `supportHeight`, static equilibrium orientations `IsStaticEquilibrium`, monostatic
     convex body predicate `IsGomboc`, and proof that `twoUnitOverlapClump` admits multiple
     distinct local height minima (explaining metastable trapping of low-energy pebble Gömböcs).

All declarations are proved from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Periodic boundaries (Section 3.7)**: `minImageCoord`, `minImageCoord_def`,
  `minImageCoord_apply`, `minImageCoord_mem_Ico`, `minImageCoord_add_int_mul`,
  `minImageCoord_eq_self`, `minImageVec`, `minImageVec_def`, `minImageVec_apply`,
  `minImageVec_mem_Ico`, `minImageVec_add_lattice`, `minImageVec_eq_sub`,
  `clumpPeriodicTorque`, `clumpPeriodicTorque_def`, `clumpPeriodicTorque_apply`,
  `clumpPeriodicTorque_add_lattice`, `clumpPeriodicTorque_eq_euclidean`.
- **Random orientations & non-overlapping clumps (Section 3.8)**: `randomClumpRotation`,
  `randomClumpRotation_def`, `randomClumpRotation_apply`,
  `randomClumpRotation_mem_specialOrthogonalGroup`, `randomClumpRotation_mulVec_e2`,
  `randomClumpRotationSO`, `randomClumpRotationSO_def`, `coe_randomClumpRotationSO`,
  `map_randomClumpRotationSO_uniformMeasure`, `hasLaw_randomClumpRotationSO_of_indep`,
  `rigidTransformClump`, `rigidTransformClump_def`, `rigidTransformClump_rho`,
  `rigidTransformClump_center`, `rigidTransformClump_radius`,
  `pebbleClumpMass_rigidTransformClump`, `pebbleClumpCOM_rigidTransformClump`,
  `dist_rigidTransformClump_center`, `pairwiseDisjointBalls_rigidTransformClump`,
  `NonOverlappingClumps`, `nonOverlappingClumps_def`, `nonOverlappingClumps_iff`,
  `nonOverlappingClumps_of_add_le_dist`, `nonOverlappingClumps_rigidTransformClump`.
- **Energy equipartition (Sections 4.2, 4.6)**: `IsEquipartitioned`, `isEquipartitioned_def`,
  `isEquipartitioned_iff`, `rot_div_trans_of_isEquipartitioned`,
  `equipartition_ratio_one_one`, `equipartition_ratio_two_one`, `equipartition_ratio_three_three`.
- **Dzhanibekov effect on a T-bar clump (Section 4.3)**: `tBarClump`, `tBarClump_def`,
  `tBarClump_rho`, `tBarClump_center`, `tBarClump_radius`, `tBarClump_pairwiseDisjointBalls`,
  `tBarClump_com`, `tBarPrincipalInertia`, `pebbleClumpInertiaMatrix_tBarClump`,
  `tBarPrincipalInertia_strictMono`, `tBar_matrixEulerSolution_iff_principal`,
  `tBar_rotKineticEnergyTwo_const`, `tBar_angularMomentumNormSq_const`,
  `tBar_intermediate_axis_equilibrium`, `tBar_separatrix_flip_trajectory`,
  `tBar_dzhanibekov_sign_reversal`.
- **Gömböc equilibria vs finite pebbles (Section 4.4)**: `supportHeight`, `supportHeight_def`,
  `supportHeight_apply`, `supportHeight_ball`, `supportHeight_clumpRegion`, `bodyUpDir`,
  `bodyUpDir_def`, `coe_bodyUpDir`, `IsStableEquilibriumDir`, `isStableEquilibriumDir_def`,
  `isStableEquilibriumDir_iff`, `IsUnstableEquilibriumDir`, `isUnstableEquilibriumDir_def`,
  `isUnstableEquilibriumDir_iff`, `IsStaticEquilibrium`, `isStaticEquilibrium_def`,
  `isStaticEquilibrium_iff`, `IsGomboc`, `isGomboc_def`, `isGomboc_iff`,
  `supportHeight_twoUnitOverlapClump`, `twoUnitOverlapClump_isStableEquilibriumDir_of_nonpos`,
  `twoUnitOverlapClump_multiple_local_minima`, `not_isGomboc_twoUnitOverlapClump`.

## Source correspondence

From `paper_arxiv.tex` (`arXiv:2310.05027v1`):
- **Section 3.7** (Periodic boundaries and minimum-image lever vector): `minImageCoord`,
  `minImageVec`, `minImageVec_mem_Ico`, `minImageVec_add_lattice`, `minImageVec_eq_sub`,
  `clumpPeriodicTorque`, `clumpPeriodicTorque_add_lattice`, `clumpPeriodicTorque_eq_euclidean`.
- **Section 3.8** (Random clump orientation and non-overlapping placement):
  `randomClumpRotation`, `randomClumpRotation_mulVec_e2`,
  `map_randomClumpRotationSO_uniformMeasure`, `hasLaw_randomClumpRotationSO_of_indep`,
  `rigidTransformClump`, `pebbleClumpMass_rigidTransformClump`,
  `dist_rigidTransformClump_center`, `pairwiseDisjointBalls_rigidTransformClump`,
  `NonOverlappingClumps`.
- **Section 4.2 & Section 4.6** (Energy equipartition ratios `1`, `1/2`, `1`):
  `IsEquipartitioned`, `rot_div_trans_of_isEquipartitioned`, `equipartition_ratio_one_one`,
  `equipartition_ratio_two_one`, `equipartition_ratio_three_three`.
- **Section 4.3** (Dzhanibekov effect on a T-shaped clump): `tBarClump`,
  `tBarClump_pairwiseDisjointBalls`, `pebbleClumpInertiaMatrix_tBarClump`,
  `tBarPrincipalInertia_strictMono`, `tBar_rotKineticEnergyTwo_const`,
  `tBar_angularMomentumNormSq_const`, `tBar_intermediate_axis_equilibrium`,
  `tBar_separatrix_flip_trajectory`, `tBar_dzhanibekov_sign_reversal`.
- **Section 4.4** (Gömböc static equilibria vs finite-pebble metastable minima):
  `supportHeight`, `IsStaticEquilibrium`, `IsGomboc`, `supportHeight_twoUnitOverlapClump`,
  `twoUnitOverlapClump_multiple_local_minima`, `not_isGomboc_twoUnitOverlapClump`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_05027

open MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace

/-! ### 1. Periodic boundary minimum-image convention (Section 3.7) -/

section PeriodicBoundaries

/-- One-dimensional minimum-image displacement `L * (Int.fract (d / L + 1 / 2) - 1 / 2)`
mapping a raw coordinate separation `d` into `[-L / 2, L / 2)` for box period `L > 0`. -/
noncomputable def minImageCoord (L d : ℝ) : ℝ :=
  L * (Int.fract (d / L + 1 / 2) - 1 / 2)

/-- Definitional unfolding of `minImageCoord`. -/
theorem minImageCoord_def (L d : ℝ) :
    minImageCoord L d = L * (Int.fract (d / L + 1 / 2) - 1 / 2) := rfl

/-- Pointwise evaluation of `minImageCoord`. -/
@[simp, grind =] theorem minImageCoord_apply (L d : ℝ) :
    minImageCoord L d = L * (Int.fract (d / L + 1 / 2) - 1 / 2) := rfl

/-- For positive box length `0 < L`, `minImageCoord L d` lies in `[-L / 2, L / 2)`. -/
theorem minImageCoord_mem_Ico {L : ℝ} (hL : 0 < L) (d : ℝ) :
    minImageCoord L d ∈ Set.Ico (-L / 2) (L / 2) := by
  have h0 : 0 ≤ Int.fract (d / L + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (d / L + 1 / 2) < 1 := Int.fract_lt_one _
  rw [minImageCoord_def, Set.mem_Ico]
  constructor
  · nlinarith
  · nlinarith

/-- Invariance of `minImageCoord` under integer multiples `k * L` of a nonzero period `L`. -/
theorem minImageCoord_add_int_mul {L : ℝ} (hL : L ≠ 0) (d : ℝ) (k : ℤ) :
    minImageCoord L (d + (k : ℝ) * L) = minImageCoord L d := by
  rw [minImageCoord_def, minImageCoord_def]
  have hdiv : (d + (k : ℝ) * L) / L + 1 / 2 = (d / L + 1 / 2) + (k : ℝ) := by
    field_simp [hL]; ring
  rw [hdiv, Int.fract_add_intCast]

/-- Whenever `d ∈ [-L / 2, L / 2)` with `0 < L`, `minImageCoord L d` equals `d`. -/
theorem minImageCoord_eq_self {L d : ℝ} (hL : 0 < L) (hd : d ∈ Set.Ico (-L / 2) (L / 2)) :
    minImageCoord L d = d := by
  rw [Set.mem_Ico] at hd
  have hlo : 0 ≤ d / L + 1 / 2 := by
    have : -1 / 2 ≤ d / L := (le_div_iff₀ hL).mpr (by linarith)
    linarith
  have hhi : d / L + 1 / 2 < 1 := by
    have : d / L < 1 / 2 := (div_lt_iff₀ hL).mpr (by linarith)
    linarith
  rw [minImageCoord_def, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]
  have hsimp : d / L + 1 / 2 - 1 / 2 = d / L := by ring
  rw [hsimp, mul_div_cancel₀ d hL.ne']

/-- Three-dimensional minimum-image displacement vector from `y` to `x` in an orthogonal
periodic box with side lengths `L : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def minImageVec (L x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ minImageCoord (L k) (x k - y k)

/-- Definitional unfolding of `minImageVec`. -/
theorem minImageVec_def (L x y : EuclideanSpace ℝ (Fin 3)) :
    minImageVec L x y = WithLp.toLp 2 fun k ↦ minImageCoord (L k) (x k - y k) := rfl

/-- Coordinate `k` of `minImageVec L x y`. -/
@[simp, grind =] theorem minImageVec_apply (L x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    minImageVec L x y k = minImageCoord (L k) (x k - y k) := rfl

/-- When `0 < L k` for all axes `k`, each component of `minImageVec L x y` lies in
`[-L k / 2, L k / 2)`. -/
theorem minImageVec_mem_Ico {L : EuclideanSpace ℝ (Fin 3)} (hL : ∀ k : Fin 3, 0 < L k)
    (x y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    minImageVec L x y k ∈ Set.Ico (-L k / 2) (L k / 2) :=
  minImageCoord_mem_Ico (hL k) (x k - y k)

/-- Exact lattice-shift invariance of `minImageVec` under periodic boundary crossings of `x`
by `n k * L k` and `y` by `m k * L k`. -/
theorem minImageVec_add_lattice {L : EuclideanSpace ℝ (Fin 3)} (hL : ∀ k : Fin 3, L k ≠ 0)
    (x y : EuclideanSpace ℝ (Fin 3)) (n m : Fin 3 → ℤ) :
    minImageVec L (x + WithLp.toLp 2 fun k ↦ (n k : ℝ) * L k)
        (y + WithLp.toLp 2 fun k ↦ (m k : ℝ) * L k) =
      minImageVec L x y := by
  ext k
  simp only [minImageVec_apply, PiLp.add_apply]
  have hdiff : (x k + (n k : ℝ) * L k) - (y k + (m k : ℝ) * L k) =
      (x k - y k) + ((n k - m k : ℤ) : ℝ) * L k := by
    push_cast; ring
  rw [hdiff, minImageCoord_add_int_mul (hL k)]

/-- When `x k - y k ∈ [-L k / 2, L k / 2)` along every axis (`0 < L k`), `minImageVec L x y`
coincides with the Euclidean displacement `x - y`. -/
theorem minImageVec_eq_sub {L : EuclideanSpace ℝ (Fin 3)} (hL : ∀ k : Fin 3, 0 < L k)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hmem : ∀ k : Fin 3, x k - y k ∈ Set.Ico (-L k / 2) (L k / 2)) :
    minImageVec L x y = x - y := by
  ext k
  simp only [minImageVec_apply, PiLp.sub_apply]
  exact minImageCoord_eq_self (hL k) (hmem k)

/-- Total torque accumulated on a clump at center `x_c` from pebble forces `F j` and contact
torques `T j` using minimum-image lever arms `minImageVec L (x j) x_c`. -/
noncomputable def clumpPeriodicTorque {ι : Type*} [Fintype ι]
    (L x_c : EuclideanSpace ℝ (Fin 3)) (x F T : ι → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ j : ι, WithLp.toLp 2 ((minImageVec L (x j) x_c).ofLp ⨯₃ (F j).ofLp + (T j).ofLp)

/-- Definitional unfolding of `clumpPeriodicTorque`. -/
theorem clumpPeriodicTorque_def {ι : Type*} [Fintype ι]
    (L x_c : EuclideanSpace ℝ (Fin 3)) (x F T : ι → EuclideanSpace ℝ (Fin 3)) :
    clumpPeriodicTorque L x_c x F T =
      ∑ j : ι, WithLp.toLp 2 ((minImageVec L (x j) x_c).ofLp ⨯₃ (F j).ofLp + (T j).ofLp) := rfl

/-- Coordinate `k` of `clumpPeriodicTorque`. -/
@[simp, grind =] theorem clumpPeriodicTorque_apply {ι : Type*} [Fintype ι]
    (L x_c : EuclideanSpace ℝ (Fin 3)) (x F T : ι → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    clumpPeriodicTorque L x_c x F T k =
      ∑ j : ι, (((minImageVec L (x j) x_c).ofLp ⨯₃ (F j).ofLp) k + T j k) := by
  simp [clumpPeriodicTorque_def, Finset.sum_apply]

/-- `clumpPeriodicTorque` is invariant under independent periodic boundary crossings of the
clump center `x_c` and every constituent pebble position `x j`. -/
theorem clumpPeriodicTorque_add_lattice {ι : Type*} [Fintype ι]
    {L : EuclideanSpace ℝ (Fin 3)} (hL : ∀ k : Fin 3, L k ≠ 0)
    (x_c : EuclideanSpace ℝ (Fin 3)) (x F T : ι → EuclideanSpace ℝ (Fin 3))
    (m_c : Fin 3 → ℤ) (n : ι → Fin 3 → ℤ) :
    clumpPeriodicTorque L (x_c + WithLp.toLp 2 fun k ↦ (m_c k : ℝ) * L k)
        (fun j ↦ x j + WithLp.toLp 2 fun k ↦ (n j k : ℝ) * L k) F T =
      clumpPeriodicTorque L x_c x F T := by
  simp only [clumpPeriodicTorque_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [minImageVec_add_lattice hL (x j) x_c (n j) m_c]

/-- Inside the central periodic cell (`x j k - x_c k ∈ [-L k / 2, L k / 2)`),
`clumpPeriodicTorque` equals the standard Euclidean torque sum `∑ j, ((x j - x_c) ⨯₃ F j + T j)`. -/
theorem clumpPeriodicTorque_eq_euclidean {ι : Type*} [Fintype ι]
    {L : EuclideanSpace ℝ (Fin 3)} (hL : ∀ k : Fin 3, 0 < L k)
    (x_c : EuclideanSpace ℝ (Fin 3)) (x F T : ι → EuclideanSpace ℝ (Fin 3))
    (hmem : ∀ (j : ι) (k : Fin 3), x j k - x_c k ∈ Set.Ico (-L k / 2) (L k / 2)) :
    clumpPeriodicTorque L x_c x F T =
      ∑ j : ι, WithLp.toLp 2 ((x j - x_c).ofLp ⨯₃ (F j).ofLp + (T j).ofLp) := by
  simp only [clumpPeriodicTorque_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [minImageVec_eq_sub hL (hmem j)]

end PeriodicBoundaries

/-! ### 2. Random clump orientations and non-overlapping placement (Section 3.8) -/

section RandomClumpGeneration

/-- Proper $Z$–$Y$–$Z$ random rotation matrix `Dynamics.eulerZYZ φ (Real.arccos p) α`: first
rotates counterclockwise about $n_3$ by `α`, then maps $n_3$ to the spherical direction
`(sin θ cos φ, sin θ sin φ, cos θ)` with `θ = arccos p`. -/
noncomputable def randomClumpRotation (α p φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.eulerZYZ φ (Real.arccos p) α

/-- Definitional unfolding of `randomClumpRotation`. -/
theorem randomClumpRotation_def (α p φ : ℝ) :
    randomClumpRotation α p φ = Dynamics.eulerZYZ φ (Real.arccos p) α := rfl

/-- Entry `(i, j)` of `randomClumpRotation α p φ`. -/
@[simp, grind =] theorem randomClumpRotation_apply (α p φ : ℝ) (i j : Fin 3) :
    randomClumpRotation α p φ i j = Dynamics.eulerZYZ φ (Real.arccos p) α i j := rfl

/-- Every `randomClumpRotation α p φ` belongs to `SO(3)`. -/
theorem randomClumpRotation_mem_specialOrthogonalGroup (α p φ : ℝ) :
    randomClumpRotation α p φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Dynamics.eulerZYZ_mem_specialOrthogonalGroup φ (Real.arccos p) α

/-- Action of `randomClumpRotation α p φ` on the third basis vector `n₃ = ![0, 0, 1]`,
matching `n₃^{rot} = (sin θ cos φ, sin θ sin φ, cos θ)` with `θ = arccos p`. -/
theorem randomClumpRotation_mulVec_e2 (α p φ : ℝ) :
    randomClumpRotation α p φ *ᵥ ![0, 0, 1] =
      ![Real.sin (Real.arccos p) * Real.cos φ,
        Real.sin (Real.arccos p) * Real.sin φ,
        Real.cos (Real.arccos p)] := by
  rw [randomClumpRotation_def, Dynamics.eulerZYZ_mulVec_e2]
  ext i
  fin_cases i <;> simp [mul_comm]

/-- `SO(3)`-valued random clump rotation element corresponding to `(α, p, φ)`. -/
noncomputable def randomClumpRotationSO (α p φ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨randomClumpRotation α p φ, randomClumpRotation_mem_specialOrthogonalGroup α p φ⟩

/-- Definitional unfolding of `randomClumpRotationSO` as `eulerZYZSO φ p α`. -/
theorem randomClumpRotationSO_def (α p φ : ℝ) :
    randomClumpRotationSO α p φ = Matrix.SpecialOrthogonalGroup.eulerZYZSO φ p α := rfl

/-- Underlying `3 × 3` matrix of `randomClumpRotationSO α p φ`. -/
@[simp, grind =] theorem coe_randomClumpRotationSO (α p φ : ℝ) :
    (randomClumpRotationSO α p φ : Matrix (Fin 3) (Fin 3) ℝ) = randomClumpRotation α p φ := rfl

/-- Pushing the product measure `Uniform(0, 2π) ⊗ Uniform(-1, 1) ⊗ Uniform(0, 2π)` forward
under `(φ, p, α) ↦ randomClumpRotationSO α p φ` yields the normalized Haar probability measure
on `SO(3)`. -/
theorem map_randomClumpRotationSO_uniformMeasure :
    (((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)).prod
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
        (fun x : (ℝ × ℝ) × ℝ ↦ randomClumpRotationSO x.2 x.1.2 x.1.1) =
      Matrix.SpecialOrthogonalGroup.haarProbMeasure 3 :=
  Matrix.SpecialOrthogonalGroup.map_eulerZYZSO_uniformMeasure

/-- If `A ~ Uniform(0, 2π)`, `P_z ~ Uniform(-1, 1)`, and `Φ ~ Uniform(0, 2π)` are jointly
independent random variables, then `randomClumpRotationSO A P_z Φ` is Haar-distributed on
`SO(3)` (equal probability of every orientation). -/
theorem hasLaw_randomClumpRotationSO_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A P_z Φ : Ω → ℝ}
    (hA : ProbabilityTheory.HasLaw A (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P)
    (hPz : ProbabilityTheory.HasLaw P_z (TauCeti.Probability.uniformMeasure (-1) 1) P)
    (hΦ : ProbabilityTheory.HasLaw Φ (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P)
    (hInd : ProbabilityTheory.iIndepFun ![A, P_z, Φ] P) :
    ProbabilityTheory.HasLaw (fun ω ↦ randomClumpRotationSO (A ω) (P_z ω) (Φ ω))
      (Matrix.SpecialOrthogonalGroup.haarProbMeasure 3) P := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  have hcomp : (fun i ↦ ![A, P_z, Φ] (σ i)) = ![Φ, P_z, A] := by
    ext i
    fin_cases i <;> rfl
  have hInd' : ProbabilityTheory.iIndepFun ![Φ, P_z, A] P := by
    rw [← hcomp]
    exact ProbabilityTheory.iIndepFun.precomp σ.injective hInd
  exact hΦ.eulerZYZSO_of_indep hPz hA hInd'

/-- Rigid transformation of a pebble clump `C` by rotation `R` and translation `t`. -/
noncomputable def rigidTransformClump {ι : Type*} (C : PebbleClump ι)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) : PebbleClump ι where
  ρ := C.ρ
  center i := t + WithLp.toLp 2 (R *ᵥ (C.center i).ofLp)
  radius := C.radius

/-- Definitional unfolding of `rigidTransformClump`. -/
theorem rigidTransformClump_def {ι : Type*} (C : PebbleClump ι)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    rigidTransformClump C R t =
      { ρ := C.ρ
        center := fun i ↦ t + WithLp.toLp 2 (R *ᵥ (C.center i).ofLp)
        radius := C.radius } := rfl

/-- Density of `rigidTransformClump C R t`. -/
@[simp, grind =] theorem rigidTransformClump_rho {ι : Type*} (C : PebbleClump ι)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    (rigidTransformClump C R t).ρ = C.ρ := rfl

/-- Center of pebble `i` in `rigidTransformClump C R t`. -/
@[simp, grind =] theorem rigidTransformClump_center {ι : Type*} (C : PebbleClump ι)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) (i : ι) :
    (rigidTransformClump C R t).center i = t + WithLp.toLp 2 (R *ᵥ (C.center i).ofLp) := rfl

/-- Radius of pebble `i` in `rigidTransformClump C R t`. -/
@[simp, grind =] theorem rigidTransformClump_radius {ι : Type*} (C : PebbleClump ι)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) (i : ι) :
    (rigidTransformClump C R t).radius i = C.radius i := rfl

/-- Rigid transformation preserves total pebble clump mass. -/
theorem pebbleClumpMass_rigidTransformClump {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    pebbleClumpMass (rigidTransformClump C R t) = pebbleClumpMass C := rfl

/-- For a clump with nonzero total mass `pebbleClumpMass C ≠ 0`, rigid transformation transforms
the center of mass equivariantly as `t + R *ᵥ pebbleClumpCOM C`. -/
theorem pebbleClumpCOM_rigidTransformClump {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (hM : pebbleClumpMass C ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    pebbleClumpCOM (rigidTransformClump C R t) =
      t + WithLp.toLp 2 (R *ᵥ (pebbleClumpCOM C).ofLp) := by
  ext a
  simp only [pebbleClumpCOM_apply, pebbleClumpFirstMoment_apply,
    pebbleClumpMass_rigidTransformClump, pebbleMass_apply, rigidTransformClump_rho,
    rigidTransformClump_radius, rigidTransformClump_center, PiLp.add_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) = pebbleClumpMass C from rfl,
    inv_mul_cancel_left₀ hM]
  have h0 : ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) * (R a 0 * (C.center j).ofLp 0) =
      R a 0 * ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) * (C.center j).ofLp 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) * (R a 1 * (C.center j).ofLp 1) =
      R a 1 * ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) * (C.center j).ofLp 1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) * (R a 2 * (C.center j).ofLp 2) =
      R a 2 * ∑ j : ι, Dynamics.ballMass C.ρ (C.radius j) * (C.center j).ofLp 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination (pebbleClumpMass C)⁻¹ * h0 + (pebbleClumpMass C)⁻¹ * h1 +
    (pebbleClumpMass C)⁻¹ * h2

/-- Proper orthogonal transformation `R ∈ SO(3)` preserves all pairwise inter-pebble distances. -/
theorem dist_rigidTransformClump_center {ι : Type*} (C : PebbleClump ι)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (i j : ι) :
    dist ((rigidTransformClump C R t).center i) ((rigidTransformClump C R t).center j) =
      dist (C.center i) (C.center j) :=
  dist_const_of_specialOrthogonal_motion (fun _ ↦ t) (fun _ ↦ R) (fun _ ↦ hR) C.center 0 i j

/-- Proper orthogonal transformation `R ∈ SO(3)` preserves `PairwiseDisjointBalls`. -/
theorem pairwiseDisjointBalls_rigidTransformClump {ι : Type*} {C : PebbleClump ι}
    (hdisj : PairwiseDisjointBalls C) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    PairwiseDisjointBalls (rigidTransformClump C R t) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hRt : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Rᵀ *ᵥ (x - t).ofLp)
  have hdist_eq : ∀ k : ι,
      dist y (C.center k) = dist x ((rigidTransformClump C R t).center k) := fun k ↦ by
    have hdiff : (y - C.center k).ofLp =
        Rᵀ *ᵥ (x - (rigidTransformClump C R t).center k).ofLp := by
      ext a
      simp [y, rigidTransformClump_center, sub_add_eq_sub_sub, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hRt]
    have hsq : ‖y - C.center k‖ ^ 2 = ‖x - (rigidTransformClump C R t).center k‖ ^ 2 := by
      have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1
      rw [hnorm_eq, hnorm_eq, hdiff, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.transpose_transpose R, hRRt, Matrix.one_mulVec]
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hyi : y ∈ pebbleBall C i := by
    rw [mem_pebbleBall_iff, hdist_eq i]
    exact (mem_pebbleBall_iff (rigidTransformClump C R t) i x).mp hxi
  have hyj : y ∈ pebbleBall C j := by
    rw [mem_pebbleBall_iff, hdist_eq j]
    exact (mem_pebbleBall_iff (rigidTransformClump C R t) j x).mp hxj
  exact Set.disjoint_left.mp (hdisj hij) hyi hyj

/-- Multi-clump non-overlap predicate: no pebble of clump `a` overlaps any pebble of clump `b`
for distinct clump indices `a ≠ b`. -/
def NonOverlappingClumps {κ : Type*} {ι : κ → Type*}
    (clumps : ∀ a : κ, PebbleClump (ι a)) : Prop :=
  ∀ ⦃a b : κ⦄, a ≠ b → ∀ (i : ι a) (j : ι b),
    Disjoint (pebbleBall (clumps a) i) (pebbleBall (clumps b) j)

/-- Definitional unfolding of `NonOverlappingClumps`. -/
theorem nonOverlappingClumps_def {κ : Type*} {ι : κ → Type*}
    (clumps : ∀ a : κ, PebbleClump (ι a)) :
    NonOverlappingClumps clumps =
      ∀ ⦃a b : κ⦄, a ≠ b → ∀ (i : ι a) (j : ι b),
        Disjoint (pebbleBall (clumps a) i) (pebbleBall (clumps b) j) := rfl

/-- Equivalence unfolding of `NonOverlappingClumps`. -/
@[simp, grind =] theorem nonOverlappingClumps_iff {κ : Type*} {ι : κ → Type*}
    {clumps : ∀ a : κ, PebbleClump (ι a)} :
    NonOverlappingClumps clumps ↔
      ∀ ⦃a b : κ⦄, a ≠ b → ∀ (i : ι a) (j : ι b),
        Disjoint (pebbleBall (clumps a) i) (pebbleBall (clumps b) j) := Iff.rfl

/-- Sufficient center-separation condition for `NonOverlappingClumps`. -/
theorem nonOverlappingClumps_of_add_le_dist {κ : Type*} {ι : κ → Type*}
    (clumps : ∀ a : κ, PebbleClump (ι a))
    (hsep : ∀ ⦃a b : κ⦄, a ≠ b → ∀ (i : ι a) (j : ι b),
      (clumps a).radius i + (clumps b).radius j ≤
        dist ((clumps a).center i) ((clumps b).center j)) :
    NonOverlappingClumps clumps := by
  intro a b hab i j
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have htri : dist ((clumps a).center i) ((clumps b).center j) ≤
      dist x ((clumps a).center i) + dist x ((clumps b).center j) := by
    simpa [dist_comm] using dist_triangle ((clumps a).center i) x ((clumps b).center j)
  linarith [(mem_pebbleBall_iff (clumps a) i x).mp hxi,
    (mem_pebbleBall_iff (clumps b) j x).mp hxj, hsep hab i j]

/-- A global rigid transformation preserves `NonOverlappingClumps`. -/
theorem nonOverlappingClumps_rigidTransformClump {κ : Type*} {ι : κ → Type*}
    {clumps : ∀ a : κ, PebbleClump (ι a)} (hnon : NonOverlappingClumps clumps)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    NonOverlappingClumps (fun a ↦ rigidTransformClump (clumps a) R t) := by
  intro a b hab i j
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have hRt : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Rᵀ *ᵥ (x - t).ofLp)
  have hdist_eq : ∀ (c : κ) (k : ι c),
      dist y ((clumps c).center k) =
        dist x ((rigidTransformClump (clumps c) R t).center k) := fun c k ↦ by
    have hdiff : (y - (clumps c).center k).ofLp =
        Rᵀ *ᵥ (x - (rigidTransformClump (clumps c) R t).center k).ofLp := by
      ext m
      simp [y, rigidTransformClump_center, sub_add_eq_sub_sub, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hRt]
    have hsq : ‖y - (clumps c).center k‖ ^ 2 =
        ‖x - (rigidTransformClump (clumps c) R t).center k‖ ^ 2 := by
      have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1
      rw [hnorm_eq, hnorm_eq, hdiff, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.transpose_transpose R, hRRt, Matrix.one_mulVec]
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hyi : y ∈ pebbleBall (clumps a) i := by
    rw [mem_pebbleBall_iff, hdist_eq a i]
    exact (mem_pebbleBall_iff (rigidTransformClump (clumps a) R t) i x).mp hxi
  have hyj : y ∈ pebbleBall (clumps b) j := by
    rw [mem_pebbleBall_iff, hdist_eq b j]
    exact (mem_pebbleBall_iff (rigidTransformClump (clumps b) R t) j x).mp hxj
  exact Set.disjoint_left.mp (hnon hab i j) hyi hyj

end RandomClumpGeneration

/-! ### 3. Analytical benchmarks (Sections 4.2, 4.3, and 4.4) -/

section EnergyEquipartition

/-- Energy equipartition between `d_trans` translational degrees of freedom with energy
`E_trans` and `d_rot` rotational degrees of freedom with energy `E_rot`. -/
def IsEquipartitioned (d_trans d_rot : ℕ) (E_trans E_rot : ℝ) : Prop :=
  (d_rot : ℝ) * E_trans = (d_trans : ℝ) * E_rot

/-- Definitional unfolding of `IsEquipartitioned`. -/
theorem isEquipartitioned_def (d_trans d_rot : ℕ) (E_trans E_rot : ℝ) :
    IsEquipartitioned d_trans d_rot E_trans E_rot =
      ((d_rot : ℝ) * E_trans = (d_trans : ℝ) * E_rot) := rfl

/-- Equivalence unfolding of `IsEquipartitioned`. -/
@[simp, grind =] theorem isEquipartitioned_iff {d_trans d_rot : ℕ} {E_trans E_rot : ℝ} :
    IsEquipartitioned d_trans d_rot E_trans E_rot ↔
      (d_rot : ℝ) * E_trans = (d_trans : ℝ) * E_rot := Iff.rfl

/-- Under equipartition with `0 < d_trans` and `0 < E_trans`, the rotational-to-translational
kinetic energy ratio equals `d_rot / d_trans`. -/
theorem rot_div_trans_of_isEquipartitioned {d_trans d_rot : ℕ} {E_trans E_rot : ℝ}
    (hd : 0 < d_trans) (hE : 0 < E_trans)
    (heq : IsEquipartitioned d_trans d_rot E_trans E_rot) :
    E_rot / E_trans = (d_rot : ℝ) / (d_trans : ℝ) := by
  have hd_ne : (d_trans : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [div_eq_div_iff hE.ne' hd_ne]
  linarith [isEquipartitioned_iff.mp heq]

/-- Section 4.2 benchmark (`1` translational, `1` rotational DOF): `E_rot / E_trans = 1`. -/
theorem equipartition_ratio_one_one {E_trans E_rot : ℝ} (hE : 0 < E_trans)
    (heq : IsEquipartitioned 1 1 E_trans E_rot) :
    E_rot / E_trans = 1 := by
  simpa using rot_div_trans_of_isEquipartitioned Nat.one_pos hE heq

/-- Section 4.2 benchmark (`2` translational, `1` rotational DOF): `E_rot / E_trans = 1 / 2`. -/
theorem equipartition_ratio_two_one {E_trans E_rot : ℝ} (hE : 0 < E_trans)
    (heq : IsEquipartitioned 2 1 E_trans E_rot) :
    E_rot / E_trans = 1 / 2 := by
  simpa using rot_div_trans_of_isEquipartitioned (by norm_num : 0 < 2) hE heq

/-- Section 4.6 benchmark (`3` translational, `3` rotational DOF in a triply periodic box):
`E_rot / E_trans = 1`. -/
theorem equipartition_ratio_three_three {E_trans E_rot : ℝ} (hE : 0 < E_trans)
    (heq : IsEquipartitioned 3 3 E_trans E_rot) :
    E_rot / E_trans = 1 := by
  simpa using rot_div_trans_of_isEquipartitioned (by norm_num : 0 < 3) hE heq

end EnergyEquipartition

section DzhanibekovTBar

/-- Concrete asymmetric 4-pebble T-bar clump (`ρ = 1`, radius `1 / 2`) with stem at
`(-3, 0, 0)`, junction at `(1, 0, 0)`, and crossbar tips at `(1, -2, 0)` and `(1, 2, 0)`. -/
noncomputable def tBarClump : PebbleClump (Fin 4) where
  ρ := 1
  center := ![WithLp.toLp 2 ![-3, 0, 0], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![1, -2, 0], WithLp.toLp 2 ![1, 2, 0]]
  radius := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Definitional unfolding of `tBarClump`. -/
theorem tBarClump_def :
    tBarClump =
      { ρ := 1
        center := ![WithLp.toLp 2 ![-3, 0, 0], WithLp.toLp 2 ![1, 0, 0],
          WithLp.toLp 2 ![1, -2, 0], WithLp.toLp 2 ![1, 2, 0]]
        radius := ![1 / 2, 1 / 2, 1 / 2, 1 / 2] } := rfl

/-- Density of `tBarClump`. -/
@[simp, grind =] theorem tBarClump_rho : tBarClump.ρ = 1 := rfl

/-- Centers of `tBarClump`. -/
@[simp, grind =] theorem tBarClump_center :
    tBarClump.center = ![WithLp.toLp 2 ![-3, 0, 0], WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![1, -2, 0], WithLp.toLp 2 ![1, 2, 0]] := rfl

/-- Radii of `tBarClump`. -/
@[simp, grind =] theorem tBarClump_radius (j : Fin 4) : tBarClump.radius j = 1 / 2 := by
  fin_cases j <;> rfl

/-- All four constituent spheres of `tBarClump` are pairwise disjoint. -/
theorem tBarClump_pairwiseDisjointBalls : PairwiseDisjointBalls tBarClump := by
  refine pairwiseDisjointBalls_of_add_le_dist tBarClump fun i j hij ↦ ?_
  rw [tBarClump_radius, tBarClump_radius]
  have hsq_ge : (1 : ℝ) ^ 2 ≤ dist (tBarClump.center i) (tBarClump.center j) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hle := (sq_le_sq₀ zero_le_one dist_nonneg).mp hsq_ge
  linarith

/-- The center of mass of `tBarClump` lies at the origin. -/
theorem tBarClump_com : pebbleClumpCOM tBarClump = 0 := by
  have hfm : pebbleClumpFirstMoment tBarClump = 0 := by
    ext a
    fin_cases a <;>
      simp [pebbleClumpFirstMoment_apply, Fin.sum_univ_four, pebbleMass_apply,
        tBarClump_rho, tBarClump_radius, tBarClump_center]
    ring
  rw [pebbleClumpCOM_def, hfm, smul_zero]

/-- Principal moments of inertia `(I₀, I₁, I₂) = (42/5, 62/5, 102/5) * (π / 6)` of `tBarClump`. -/
noncomputable def tBarPrincipalInertia : Fin 3 → ℝ :=
  ![(42 / 5 : ℝ) * (Real.pi / 6), (62 / 5 : ℝ) * (Real.pi / 6),
    (102 / 5 : ℝ) * (Real.pi / 6)]

/-- The clump inertia tensor of `tBarClump` is diagonal with entries `tBarPrincipalInertia`. -/
theorem pebbleClumpInertiaMatrix_tBarClump :
    pebbleClumpInertiaMatrix tBarClump = Matrix.diagonal tBarPrincipalInertia := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pebbleClumpInertiaMatrix_apply, Fin.sum_univ_four, pebbleLocalInertia_apply,
      Dynamics.pointInertiaMatrix_apply, pebbleShiftedCenter_apply, tBarClump_com,
      pebbleMass_apply, Dynamics.ballMass_def, tBarClump_rho, tBarClump_radius, tBarClump_center,
      tBarPrincipalInertia, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The principal moments of inertia of `tBarClump` satisfy `0 < I₀ < I₁ < I₂`. -/
theorem tBarPrincipalInertia_strictMono :
    0 < tBarPrincipalInertia 0 ∧
      tBarPrincipalInertia 0 < tBarPrincipalInertia 1 ∧
      tBarPrincipalInertia 1 < tBarPrincipalInertia 2 := by
  have hpi : (0 : ℝ) < Real.pi / 6 := by positivity
  simp only [tBarPrincipalInertia, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith

/-- Equivalence between matrix Euler solutions for `pebbleClumpInertiaMatrix tBarClump` and
principal-axis Euler solutions for `tBarPrincipalInertia`. -/
theorem tBar_matrixEulerSolution_iff_principal (Ω : ℝ → Fin 3 → ℝ) :
    Dynamics.IsMatrixEulerSolution (pebbleClumpInertiaMatrix tBarClump) Ω ↔
      Dynamics.IsPrincipalEulerSolution tBarPrincipalInertia Ω := by
  obtain ⟨h0, h01, h12⟩ := tBarPrincipalInertia_strictMono
  rw [pebbleClumpInertiaMatrix_tBarClump]
  exact Dynamics.isMatrixEulerSolution_diagonal_iff h0.ne' (h0.trans h01).ne'
    (h0.trans (h01.trans h12)).ne' Ω

/-- Conservation of rotational kinetic energy along any Euler trajectory of `tBarClump`. -/
theorem tBar_rotKineticEnergyTwo_const {Ω : ℝ → Fin 3 → ℝ}
    (hsol : Dynamics.IsPrincipalEulerSolution tBarPrincipalInertia Ω) (t₁ t₂ : ℝ) :
    Dynamics.rotKineticEnergyTwo tBarPrincipalInertia (Ω t₁) =
      Dynamics.rotKineticEnergyTwo tBarPrincipalInertia (Ω t₂) := by
  obtain ⟨h0, h01, h12⟩ := tBarPrincipalInertia_strictMono
  exact hsol.rotKineticEnergyTwo_const h0.ne' (h0.trans h01).ne'
    (h0.trans (h01.trans h12)).ne' t₁ t₂

/-- Conservation of squared angular momentum norm along any Euler trajectory of `tBarClump`. -/
theorem tBar_angularMomentumNormSq_const {Ω : ℝ → Fin 3 → ℝ}
    (hsol : Dynamics.IsPrincipalEulerSolution tBarPrincipalInertia Ω) (t₁ t₂ : ℝ) :
    Dynamics.angularMomentumNormSq tBarPrincipalInertia (Ω t₁) =
      Dynamics.angularMomentumNormSq tBarPrincipalInertia (Ω t₂) := by
  obtain ⟨h0, h01, h12⟩ := tBarPrincipalInertia_strictMono
  exact hsol.angularMomentumNormSq_const h0.ne' (h0.trans h01).ne'
    (h0.trans (h01.trans h12)).ne' t₁ t₂

/-- Steady rotation of `tBarClump` purely around its intermediate principal axis `e₁` is a
stationary Euler equilibrium. -/
theorem tBar_intermediate_axis_equilibrium (ω₁ : ℝ) :
    Dynamics.IsPrincipalEulerSolution tBarPrincipalInertia (fun _ : ℝ ↦ ![0, ω₁, 0]) ∧
      Dynamics.IsMatrixEulerSolution (pebbleClumpInertiaMatrix tBarClump)
        (fun _ : ℝ ↦ ![0, ω₁, 0]) := by
  have hsol : Dynamics.IsPrincipalEulerSolution tBarPrincipalInertia (fun _ : ℝ ↦ ![0, ω₁, 0]) :=
    fun t ↦ by
      have hf : Dynamics.eulerField tBarPrincipalInertia ![0, ω₁, 0] = 0 := by
        ext i; fin_cases i <;> simp [Dynamics.eulerField_apply_zero,
          Dynamics.eulerField_apply_one, Dynamics.eulerField_apply_two]
      rw [hf]
      exact hasDerivAt_const t _
  exact ⟨hsol, (tBar_matrixEulerSolution_iff_principal _).mpr hsol⟩

/-- Homoclinic separatrix trajectory (`|C|^2 = 2K I₁`) on `tBarClump` via
`Dynamics.eulerJacobiCurve`, conserving `2K` and `|C|^2` and evolving via `sech` and `tanh`. -/
theorem tBar_separatrix_flip_trajectory {twoK sx sz : ℝ} (hK : 0 < twoK)
    (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) :
    let I := tBarPrincipalInertia
    let Ω := Dynamics.eulerJacobiCurve I twoK (I 1 * twoK) sx sz 0
    Dynamics.IsPrincipalEulerSolution I Ω ∧
      Dynamics.IsMatrixEulerSolution (pebbleClumpInertiaMatrix tBarClump) Ω ∧
      (∀ t : ℝ, Dynamics.rotKineticEnergyTwo I (Ω t) = twoK) ∧
      (∀ t : ℝ, Dynamics.angularMomentumNormSq I (Ω t) = I 1 * twoK) ∧
      ∀ t : ℝ, Ω t =
        ![sx * Dynamics.eulerAmp₀ I twoK (I 1 * twoK) *
            (Real.cosh (sx * sz * Dynamics.eulerRate I twoK (I 1 * twoK) * t))⁻¹,
          Dynamics.eulerAmp₁ I twoK (I 1 * twoK) *
            Real.tanh (sx * sz * Dynamics.eulerRate I twoK (I 1 * twoK) * t),
          sz * Dynamics.eulerAmp₂ I twoK (I 1 * twoK) *
            (Real.cosh (sx * sz * Dynamics.eulerRate I twoK (I 1 * twoK) * t))⁻¹] := by
  intro I Ω
  obtain ⟨h0, h01, h12⟩ := tBarPrincipalInertia_strictMono
  have hlow : I 0 * twoK < I 1 * twoK := mul_lt_mul_of_pos_right h01 hK
  have hhigh : I 1 * twoK < I 2 * twoK := mul_lt_mul_of_pos_right h12 hK
  have hsol := Dynamics.isPrincipalEulerSolution_eulerJacobiCurve h0 h01 h12 hlow hhigh hsx hsz 0
  refine ⟨hsol, (tBar_matrixEulerSolution_iff_principal Ω).mpr hsol,
    fun t ↦ Dynamics.rotKineticEnergyTwo_eulerJacobiCurve h0 h01 h12 hlow hhigh hsx hsz 0 t,
    fun t ↦ Dynamics.angularMomentumNormSq_eulerJacobiCurve h0 h01 h12 hlow hhigh hsx hsz 0 t,
    fun t ↦ ?_⟩
  simpa only [Ω, add_zero] using Dynamics.eulerJacobiCurve_separatrix h01 h12 hK sx sz 0 t

/-- Dzhanibekov sign reversal along the separatrix of `tBarClump`: for any `t > 0`, the
intermediate-axis angular velocity `Ω₁` reverses sign between `-t` and `+t` (`Ω (-t) 1 = -Ω t 1`
and `Ω (-t) 1 * Ω t 1 < 0`), while `Ω 0 1 = 0`. -/
theorem tBar_dzhanibekov_sign_reversal {twoK sx sz : ℝ} (hK : 0 < twoK)
    (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) {t : ℝ} (ht : 0 < t) :
    let I := tBarPrincipalInertia
    let Ω := Dynamics.eulerJacobiCurve I twoK (I 1 * twoK) sx sz 0
    Ω 0 1 = 0 ∧ Ω (-t) 1 = -Ω t 1 ∧ Ω (-t) 1 * Ω t 1 < 0 := by
  intro I Ω
  obtain ⟨h0, h01, h12⟩ := tBarPrincipalInertia_strictMono
  obtain ⟨_, _, _, _, hsep⟩ := tBar_separatrix_flip_trajectory hK hsx hsz
  have hlow : I 0 * twoK < I 1 * twoK := mul_lt_mul_of_pos_right h01 hK
  have hhigh : I 1 * twoK < I 2 * twoK := mul_lt_mul_of_pos_right h12 hK
  have hA1 : 0 < Dynamics.eulerAmp₁ I twoK (I 1 * twoK) :=
    Dynamics.eulerAmp₁_pos h0 h01 h12 hhigh
  have hrate : 0 < Dynamics.eulerRate I twoK (I 1 * twoK) :=
    Dynamics.eulerRate_pos h0 h01 h12 hlow
  have hsx_ne : sx ≠ 0 := by intro h; rw [h] at hsx; norm_num at hsx
  have hsz_ne : sz ≠ 0 := by intro h; rw [h] at hsz; norm_num at hsz
  have h0_eq : Ω 0 1 = 0 := by
    dsimp only [Ω]; rw [hsep 0]; simp
  have hneg_eq : Ω (-t) 1 = -Ω t 1 := by
    dsimp only [Ω]; rw [hsep (-t), hsep t]; simp [mul_neg, Real.tanh_neg]
  have ht_ne : Ω t 1 ≠ 0 := by
    dsimp only [Ω]; rw [hsep t]; simp only [Matrix.cons_val_one]
    refine mul_ne_zero hA1.ne' ?_
    intro htanh
    let arg := sx * sz * Dynamics.eulerRate I twoK (I 1 * twoK) * t
    have harg : arg = 0 := by
      have hsinh : Real.sinh arg = 0 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at htanh
        exact htanh.resolve_right (Real.cosh_pos _).ne'
      rw [Real.sinh_eq] at hsinh
      have hexp : Real.exp arg = Real.exp (-arg) := by linarith
      have heq := Real.exp_injective hexp
      linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsx_ne hsz_ne) hrate.ne') ht.ne' harg
  refine ⟨h0_eq, hneg_eq, ?_⟩
  rw [hneg_eq]
  nlinarith [sq_pos_of_ne_zero ht_ne]

end DzhanibekovTBar

section GombocStaticEquilibria

/-- Support height function `h_K(u) = sup_{x ∈ K} (x · u)` of a subset `K ⊂ ℝ³`. -/
noncomputable def supportHeight (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp ⬝ᵥ u.ofLp) '' K)

/-- Definitional unfolding of `supportHeight`. -/
theorem supportHeight_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) :
    supportHeight K u = sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp ⬝ᵥ u.ofLp) '' K) := rfl

/-- Evaluation of `supportHeight`. -/
@[simp, grind =] theorem supportHeight_apply (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) :
    supportHeight K u = sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp ⬝ᵥ u.ofLp) '' K) := rfl

/-- Support height of an open ball `Metric.ball c r` (`0 < r`) along a unit vector `‖u‖ = 1`
equals `c · u + r`. -/
theorem supportHeight_ball (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    supportHeight (Metric.ball c r) u = c.ofLp ⬝ᵥ u.ofLp + r := by
  let S := (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp ⬝ᵥ u.ofLp) '' Metric.ball c r
  have hS_ne : S.Nonempty := ⟨c.ofLp ⬝ᵥ u.ofLp, c, Metric.mem_ball_self hr, rfl⟩
  have hdot_inner : ∀ v : EuclideanSpace ℝ (Fin 3), v.ofLp ⬝ᵥ u.ofLp = inner ℝ v u := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hupper : ∀ y ∈ S, y ≤ c.ofLp ⬝ᵥ u.ofLp + r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hdiff : x.ofLp ⬝ᵥ u.ofLp - c.ofLp ⬝ᵥ u.ofLp = inner ℝ (x - c) u := by
      rw [← hdot_inner (x - c)]
      simp [sub_dotProduct]
    have hcs : inner ℝ (x - c) u ≤ ‖x - c‖ * ‖u‖ := real_inner_le_norm (x - c) u
    rw [hu, mul_one] at hcs
    linarith
  have hS_bdd : BddAbove S := ⟨c.ofLp ⬝ᵥ u.ofLp + r, hupper⟩
  rw [supportHeight_apply]
  refine le_antisymm (csSup_le hS_ne hupper) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ := min (r / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hε)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  let x : EuclideanSpace ℝ (Fin 3) := c + (r - δ) • u
  have hx_mem : x ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x - c = (r - δ) • u := by simp [x]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_lt_r), hu, mul_one]
    linarith
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [hdot_inner u, real_inner_self_eq_norm_sq, hu, one_pow]
  have hx_val : x.ofLp ⬝ᵥ u.ofLp = c.ofLp ⬝ᵥ u.ofLp + (r - δ) := by
    simp only [dotProduct, Fin.sum_univ_three, x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_three] at hu_dot
    linear_combination (r - δ) * hu_dot
  have hx_le : x.ofLp ⬝ᵥ u.ofLp ≤ sSup S := le_csSup hS_bdd ⟨x, hx_mem, rfl⟩
  linarith

/-- Support height of a finite nonempty clump region `clumpRegion C` with positive radii along
a unit vector `‖u‖ = 1` equals `max_i (C.center i · u + C.radius i)`. -/
theorem supportHeight_clumpRegion {ι : Type*} [Fintype ι] [Nonempty ι] (C : PebbleClump ι)
    (hr : ∀ i, 0 < C.radius i) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    supportHeight (clumpRegion C) u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (C.center i).ofLp ⬝ᵥ u.ofLp + C.radius i := by
  let S := (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp ⬝ᵥ u.ofLp) '' clumpRegion C
  have hi₀ : Nonempty ι := inferInstance
  obtain ⟨i₀⟩ := hi₀
  have hS_ne : S.Nonempty := by
    refine ⟨(C.center i₀).ofLp ⬝ᵥ u.ofLp, C.center i₀, ?_, rfl⟩
    rw [mem_clumpRegion_iff]
    exact ⟨i₀, by rw [dist_self]; exact hr i₀⟩
  have hupper : ∀ y ∈ S,
      y ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ (C.center i).ofLp ⬝ᵥ u.ofLp + C.radius i := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_clumpRegion_iff] at hx
    obtain ⟨i, hxi⟩ := hx
    have hball_le : x.ofLp ⬝ᵥ u.ofLp ≤ supportHeight (Metric.ball (C.center i) (C.radius i)) u := by
      refine le_csSup ?_ ⟨x, Metric.mem_ball.mpr hxi, rfl⟩
      refine ⟨(C.center i).ofLp ⬝ᵥ u.ofLp + C.radius i, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hcs : inner ℝ (z - C.center i) u ≤ ‖z - C.center i‖ * ‖u‖ := real_inner_le_norm _ _
      rw [hu, mul_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        at hcs
      simp only [dotProduct, Fin.sum_univ_three, PiLp.sub_apply] at hcs
      simp only [dotProduct, Fin.sum_univ_three]
      linarith
    rw [supportHeight_ball (C.center i) (hr i) hu] at hball_le
    exact le_trans hball_le (Finset.le_sup' (fun j ↦ (C.center j).ofLp ⬝ᵥ u.ofLp + C.radius j)
      (Finset.mem_univ i))
  refine le_antisymm (csSup_le hS_ne hupper) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [← supportHeight_ball (C.center i) (hr i) hu]
  refine csSup_le_csSup ⟨_, hupper⟩ ?_ ?_
  · exact ⟨(C.center i).ofLp ⬝ᵥ u.ofLp, C.center i, Metric.mem_ball_self (hr i), rfl⟩
  · refine Set.image_mono fun x hx ↦ ?_
    rw [mem_clumpRegion_iff]
    exact ⟨i, Metric.mem_ball.mp hx⟩

/-- Body-frame upward unit vector `Rᵀ *ᵥ e₂ ∈ Metric.sphere 0 1` for `R ∈ SO(3)`. -/
noncomputable def bodyUpDir (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hRRt : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
    have hsq : ‖(WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]) :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hdot : (∑ i : Fin 3, ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]) i ^ 2) =
          ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]) ⬝ᵥ
            ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]) := by
        simp [dotProduct, sq]
      rw [WithLp.ofLp_toLp, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, Matrix.transpose_transpose (R : Matrix (Fin 3) (Fin 3) ℝ), hRRt,
        Matrix.one_mulVec]
      simp [dotProduct, Fin.sum_univ_three]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq⟩

/-- Definitional unfolding of `bodyUpDir`. -/
theorem bodyUpDir_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (bodyUpDir R : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]) := rfl

/-- Embedded vector of `bodyUpDir R`. -/
@[simp, grind =] theorem coe_bodyUpDir (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (bodyUpDir R : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 0, 1]) := rfl

/-- Stable static equilibrium direction `u ∈ S²`: a local minimum of `v ↦ supportHeight K v`
restricted to the unit sphere `Metric.sphere 0 1`. -/
def IsStableEquilibriumDir (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  IsLocalMin (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v) u

/-- Definitional unfolding of `IsStableEquilibriumDir`. -/
theorem isStableEquilibriumDir_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsStableEquilibriumDir K u =
      IsLocalMin (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v) u :=
  rfl

/-- Equivalence unfolding of `IsStableEquilibriumDir`. -/
@[simp, grind =] theorem isStableEquilibriumDir_iff {K : Set (EuclideanSpace ℝ (Fin 3))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    IsStableEquilibriumDir K u ↔
      IsLocalMin (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v) u :=
  Iff.rfl

/-- Unstable static equilibrium direction `u ∈ S²`: a local maximum of `v ↦ supportHeight K v`
restricted to the unit sphere `Metric.sphere 0 1`. -/
def IsUnstableEquilibriumDir (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  IsLocalMax (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v) u

/-- Definitional unfolding of `IsUnstableEquilibriumDir`. -/
theorem isUnstableEquilibriumDir_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsUnstableEquilibriumDir K u =
      IsLocalMax (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v) u :=
  rfl

/-- Equivalence unfolding of `IsUnstableEquilibriumDir`. -/
@[simp, grind =] theorem isUnstableEquilibriumDir_iff {K : Set (EuclideanSpace ℝ (Fin 3))}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    IsUnstableEquilibriumDir K u ↔
      IsLocalMax (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v) u :=
  Iff.rfl

/-- Static equilibrium orientation `R ∈ SO(3)` of `K`: `bodyUpDir ⟨R, hR⟩ = Rᵀ *ᵥ e₂` is a
local extremum of `v ↦ supportHeight K v` on `Metric.sphere 0 1`. -/
def IsStaticEquilibrium (K : Set (EuclideanSpace ℝ (Fin 3)))
    (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    IsLocalExtr (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v)
      (bodyUpDir ⟨R, hR⟩)

/-- Definitional unfolding of `IsStaticEquilibrium`. -/
theorem isStaticEquilibrium_def (K : Set (EuclideanSpace ℝ (Fin 3)))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    IsStaticEquilibrium K R =
      ∃ hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        IsLocalExtr (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v)
          (bodyUpDir ⟨R, hR⟩) := rfl

/-- Equivalence unfolding of `IsStaticEquilibrium`. -/
@[simp, grind =] theorem isStaticEquilibrium_iff {K : Set (EuclideanSpace ℝ (Fin 3))}
    {R : Matrix (Fin 3) (Fin 3) ℝ} :
    IsStaticEquilibrium K R ↔
      ∃ hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        IsLocalExtr (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ supportHeight K v)
          (bodyUpDir ⟨R, hR⟩) := Iff.rfl

/-- A Gömböc `K ⊂ ℝ³` (Várkonyi–Domokos 2006): a nonempty compact convex body possessing a unique
stable static equilibrium direction and a unique unstable static equilibrium direction on `S²`. -/
def IsGomboc (K : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧
    (∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsStableEquilibriumDir K u) ∧
    (∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsUnstableEquilibriumDir K u)

/-- Definitional unfolding of `IsGomboc`. -/
theorem isGomboc_def (K : Set (EuclideanSpace ℝ (Fin 3))) :
    IsGomboc K =
      (Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧
        (∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsStableEquilibriumDir K u) ∧
        (∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsUnstableEquilibriumDir K u)) :=
  rfl

/-- Equivalence unfolding of `IsGomboc`. -/
@[simp, grind =] theorem isGomboc_iff {K : Set (EuclideanSpace ℝ (Fin 3))} :
    IsGomboc K ↔
      Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧
        (∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsStableEquilibriumDir K u) ∧
        (∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsUnstableEquilibriumDir K u) :=
  Iff.rfl

private lemma fin2_sup'_univ (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm
    (Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-- Exact support height `1 + max 0 (u 0)` of the two-pebble assembly `twoUnitOverlapClump`
for any unit direction `u ∈ Metric.sphere 0 1`. -/
theorem supportHeight_twoUnitOverlapClump
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    supportHeight (clumpRegion twoUnitOverlapClump) (u : EuclideanSpace ℝ (Fin 3)) =
      1 + max 0 ((u : EuclideanSpace ℝ (Fin 3)) 0) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have hmem := u.2
    simp only [Metric.mem_sphere, dist_zero_right] at hmem
    exact hmem
  have hr : ∀ i : Fin 2, 0 < twoUnitOverlapClump.radius i := fun i ↦ by fin_cases i <;> simp
  rw [supportHeight_clumpRegion twoUnitOverlapClump hr hu, fin2_sup'_univ]
  simp only [twoUnitOverlapClump_center_zero, twoUnitOverlapClump_center_one,
    twoUnitOverlapClump_radius_zero, twoUnitOverlapClump_radius_one, dotProduct,
    Fin.sum_univ_three, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_mul, zero_mul, add_zero]
  rcases le_total 0 ((u : EuclideanSpace ℝ (Fin 3)) 0) with h | h <;> simp [h, add_comm]

/-- Every unit vector `u` with `u 0 ≤ 0` attains the global minimum support height `1` on
`twoUnitOverlapClump` and is therefore a stable equilibrium direction. -/
theorem twoUnitOverlapClump_isStableEquilibriumDir_of_nonpos
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu0 : (u : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0) :
    IsStableEquilibriumDir (clumpRegion twoUnitOverlapClump) u := by
  refine Filter.Eventually.of_forall fun v ↦ ?_
  dsimp only
  rw [supportHeight_twoUnitOverlapClump u, supportHeight_twoUnitOverlapClump v,
    max_eq_left hu0, add_zero]
  linarith [le_max_left (0 : ℝ) ((v : EuclideanSpace ℝ (Fin 3)) 0)]

/-- Concrete finite-pebble obstruction to monostability: `twoUnitOverlapClump` admits distinct
antipodal local height minima `u₊ = (0, 1, 0)` and `u₋ = (0, -1, 0)` on `S²`. -/
theorem twoUnitOverlapClump_multiple_local_minima :
    ∃ u₁ u₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      u₁ ≠ u₂ ∧
      IsStableEquilibriumDir (clumpRegion twoUnitOverlapClump) u₁ ∧
      IsStableEquilibriumDir (clumpRegion twoUnitOverlapClump) u₂ := by
  let u₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 1, 0], by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq⟩
  let u₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, -1, 0], by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![0, -1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq⟩
  refine ⟨u₁, u₂, ?_, ?_, ?_⟩
  · intro heq
    have h1 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val heq)) 1
    simp [u₁, u₂] at h1
    norm_num at h1
  · exact twoUnitOverlapClump_isStableEquilibriumDir_of_nonpos (by simp [u₁])
  · exact twoUnitOverlapClump_isStableEquilibriumDir_of_nonpos (by simp [u₂])

/-- `clumpRegion twoUnitOverlapClump` fails `IsGomboc` due to non-uniqueness of stable equilibrium
directions on `S²`. -/
theorem not_isGomboc_twoUnitOverlapClump :
    ¬ IsGomboc (clumpRegion twoUnitOverlapClump) := by
  intro hg
  obtain ⟨_, _, _, ⟨u₀, _, huniq⟩, _⟩ := isGomboc_iff.mp hg
  obtain ⟨u₁, u₂, hne, h1, h2⟩ := twoUnitOverlapClump_multiple_local_minima
  exact hne ((huniq u₁ h1).trans (huniq u₂ h2).symm)

end GombocStaticEquilibria

end Papers.arxiv_2310_05027
