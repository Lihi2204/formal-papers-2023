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

public import PaperLib.Dynamics.RigidBody.ContinuousInertia
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Geometry.Euclidean.RigidMotion

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Rigid Clumps of Spherical Pebbles: Kinematics, Inertial Properties, and Lens Overlap

Formalization of the mathematical foundations of rigid spherical-pebble clumps in
Ostanin, Angelidakis, Plath, Pourandi, Thornton, and Weinhart,
*Rigid Clumps in the MercuryDPM Particle Dynamics Code* (`arXiv:2310.05027v1`):

1. **Rigid clump geometry, 6 DOF, and constraint codimension**: `PebbleClump`, constituent balls,
   clump region, pebble masses, 6-dimensional 3D rigid motion space, `6 * (N - 1)` constraint
   codimension (`N ≥ 1`), distance invariance under `SO(3)`, and overlapping non-additivity.
2. **Particle role partition**: `ParticleRole` (`clump`, `pebble`, `sphere`) and equivalence with
   `{p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true)}`.
3. **Non-overlapping summation & Steiner**: discrete mass, first moment, COM, local inertia,
   composite inertia, separation criteria, and equality with continuous Lebesgue-integral moments.
4. **Pairwise inclusion-exclusion & lens volume**: finite-ball inclusion-exclusion off null triple
   overlaps, exact 3D spherical-cap lens volume formula (partial, disjoint, nested), and explicit
   two-pebble lens witness of volume `(5 / 12) * π`.

## Main declarations

- **Geometry & kinematics**: `PebbleClump`, `pebbleBall`, `clumpRegion`, `pebbleMass`,
  `PairwiseDisjointBalls`, `PairwiseNullOverlapBalls`, `PairwiseNullTripleOverlap`,
  `finrank_infinitesimalRigidMotion_fin_three`, `finrank_unconstrained_clumpMotions`,
  `clumpDiagMotion`, `finrank_range_clumpDiagMotion`, `clumpRelMotionConstraint`,
  `ker_clumpRelMotionConstraint`, `surjective_clumpRelMotionConstraint`,
  `finrank_range_clumpRelMotionConstraint`, `finrank_quotient_clumpDiagMotion`,
  `dist_const_of_isRigidMotion_sub`, `isRigidMotion_rel_of_specialOrthogonal`,
  `dist_const_of_specialOrthogonal_motion`.
- **Roles**: `ParticleRole`, `roleFlags`, `particleRoleEquivFlags`.
- **Non-overlapping summation**: `pebbleClumpMass`, `pebbleClumpFirstMoment`, `pebbleClumpCOM`,
  `pebbleShiftedCenter`, `pebbleLocalInertia`, `pebbleClumpInertiaMatrix`,
  `pebbleLocalInertia_eq_ball_plus_point`, `disjoint_pebbleBall_of_add_le_dist`,
  `pairwiseDisjointBalls_of_add_le_dist`, `pairwiseNullOverlapBalls_of_add_le_dist`,
  `pebbleClumpMass_eq_setMass`, `pebbleClumpFirstMoment_eq_setFirstMoment`,
  `pebbleClumpCOM_eq_setCOM`, `pebbleClumpInertiaMatrix_eq_setInertiaTensorAbout`,
  `setInertiaTensorAbout_clumpRegion_eq_composite_steiner`.
- **Inclusion-exclusion & lens volume**: `setMass_clumpRegion_sub_pair_overlaps`,
  `setFirstMoment_clumpRegion_sub_pair_overlaps`,
  `setInertiaTensorAbout_clumpRegion_sub_pair_overlaps`, `sphereLensVolume`,
  `volume_real_ball_inter_ball_of_add_le`, `volume_real_ball_inter_ball_of_le_abs_sub`,
  `volume_real_ball_inter_ball_of_lt_of_lt`, `volume_real_ball_inter_ball_eq_sphereLensVolume`,
  `setMass_clumpRegion_eq_sub_sphereLensVolume`, `twoUnitOverlapClump`,
  `twoUnitOverlapClump_lens_volume`, `twoUnitOverlapClump_nonadditive`.

## Source correspondence

From `paper_arxiv.tex` (`arXiv:2310.05027v1`):
- **Section 1.3** (Rigid clumps, 6 DOF, `6(N - 1)` constraints, overlapping non-additivity):
  `PebbleClump`, `finrank_infinitesimalRigidMotion_fin_three`, `finrank_unconstrained_clumpMotions`,
  `clumpDiagMotion`, `clumpRelMotionConstraint`, `finrank_quotient_clumpDiagMotion`,
  `dist_const_of_specialOrthogonal_motion`, `twoUnitOverlapClump_nonadditive`.
- **Section 3.2** (`isClump`/`isPebble` flags): `ParticleRole`, `roleFlags`,
  `particleRoleEquivFlags`.
- **Section 3.3.1** (Equations `(1)`--`(5)`, non-overlapping summation): `pebbleClumpMass`,
  `pebbleClumpFirstMoment`, `pebbleClumpCOM`, `pebbleShiftedCenter`, `pebbleLocalInertia`,
  `pebbleClumpInertiaMatrix`, `pebbleLocalInertia_eq_ball_plus_point`, `pebbleClumpMass_eq_setMass`,
  `pebbleClumpCOM_eq_setCOM`, `pebbleClumpInertiaMatrix_eq_setInertiaTensorAbout`,
  `setInertiaTensorAbout_clumpRegion_eq_composite_steiner`.
- **Section 3.3** (Pairwise subtraction after Parteli 2013):
  `setMass_clumpRegion_sub_pair_overlaps`, `setFirstMoment_clumpRegion_sub_pair_overlaps`,
  `setInertiaTensorAbout_clumpRegion_sub_pair_overlaps`, `sphereLensVolume`,
  `volume_real_ball_inter_ball_eq_sphereLensVolume`, `setMass_clumpRegion_eq_sub_sphereLensVolume`,
  `twoUnitOverlapClump_lens_volume`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_05027

open MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace

/-! ### 1. Rigid clumps, 6 DOF, constraint codimension, and rigid-motion invariance -/

section ClumpBasics

/-- A clump of spherical pebbles indexed by `ι` with uniform material density `ρ`, centers
`center i` in $\mathbb{R}^3$, and radii `radius i`. -/
@[ext]
structure PebbleClump (ι : Type*) where
  /-- Uniform material density of the clump pebbles. -/
  ρ : ℝ
  /-- Spatial center of each pebble in $\mathbb{R}^3$. -/
  center : ι → EuclideanSpace ℝ (Fin 3)
  /-- Radius of each pebble. -/
  radius : ι → ℝ

/-- Open ball occupied by pebble `i` of `C`. -/
noncomputable def pebbleBall {ι : Type*} (C : PebbleClump ι) (i : ι) :
    Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (C.center i) (C.radius i)

/-- Definitional unfolding of `pebbleBall`. -/
theorem pebbleBall_def {ι : Type*} (C : PebbleClump ι) (i : ι) :
    pebbleBall C i = Metric.ball (C.center i) (C.radius i) := rfl

/-- Membership characterization for `pebbleBall C i`. -/
@[simp, grind =] theorem mem_pebbleBall_iff {ι : Type*} (C : PebbleClump ι) (i : ι)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ pebbleBall C i ↔ dist x (C.center i) < C.radius i := Metric.mem_ball

/-- Spatial region occupied by a pebble clump as the union of its constituent pebble balls. -/
noncomputable def clumpRegion {ι : Type*} (C : PebbleClump ι) :
    Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, pebbleBall C i

/-- Definitional unfolding of `clumpRegion`. -/
theorem clumpRegion_def {ι : Type*} (C : PebbleClump ι) :
    clumpRegion C = ⋃ i, Metric.ball (C.center i) (C.radius i) := rfl

private lemma clumpRegion_eq_iUnion_pebbleBall {ι : Type*} (C : PebbleClump ι) :
    clumpRegion C = ⋃ i, pebbleBall C i := rfl

/-- Membership characterization for `clumpRegion C`. -/
@[simp, grind =] theorem mem_clumpRegion_iff {ι : Type*} (C : PebbleClump ι)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ clumpRegion C ↔ ∃ i, dist x (C.center i) < C.radius i := by simp [clumpRegion_def]

/-- Exact spherical mass $\frac{4}{3} \pi \rho r_i^3$ of pebble `i`. -/
noncomputable def pebbleMass {ι : Type*} (C : PebbleClump ι) (i : ι) : ℝ :=
  Dynamics.ballMass C.ρ (C.radius i)

/-- Definitional unfolding of `pebbleMass`. -/
theorem pebbleMass_def {ι : Type*} (C : PebbleClump ι) :
    pebbleMass C = fun i ↦ Dynamics.ballMass C.ρ (C.radius i) := rfl

/-- Pointwise evaluation of `pebbleMass`. -/
@[simp, grind =] theorem pebbleMass_apply {ι : Type*} (C : PebbleClump ι) (i : ι) :
    pebbleMass C i = Dynamics.ballMass C.ρ (C.radius i) := rfl

/-- Predicate stating that distinct pebbles of `C` occupy disjoint open balls. -/
def PairwiseDisjointBalls {ι : Type*} (C : PebbleClump ι) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (pebbleBall C i) (pebbleBall C j)

/-- Definitional unfolding of `PairwiseDisjointBalls`. -/
theorem pairwiseDisjointBalls_def {ι : Type*} (C : PebbleClump ι) :
    PairwiseDisjointBalls C =
      ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (pebbleBall C i) (pebbleBall C j) := rfl

/-- Equivalence unfolding of `PairwiseDisjointBalls`. -/
@[simp, grind =] theorem pairwiseDisjointBalls_iff {ι : Type*} {C : PebbleClump ι} :
    PairwiseDisjointBalls C ↔
      ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (pebbleBall C i) (pebbleBall C j) := Iff.rfl

/-- Predicate stating that pairwise overlaps between distinct pebbles have zero volume. -/
def PairwiseNullOverlapBalls {ι : Type*} (C : PebbleClump ι) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → MeasureTheory.volume (pebbleBall C i ∩ pebbleBall C j) = 0

/-- Definitional unfolding of `PairwiseNullOverlapBalls`. -/
theorem pairwiseNullOverlapBalls_def {ι : Type*} (C : PebbleClump ι) :
    PairwiseNullOverlapBalls C =
      ∀ ⦃i j : ι⦄, i ≠ j → MeasureTheory.volume (pebbleBall C i ∩ pebbleBall C j) = 0 := rfl

/-- Equivalence unfolding of `PairwiseNullOverlapBalls`. -/
@[simp, grind =] theorem pairwiseNullOverlapBalls_iff {ι : Type*} {C : PebbleClump ι} :
    PairwiseNullOverlapBalls C ↔
      ∀ ⦃i j : ι⦄, i ≠ j → MeasureTheory.volume (pebbleBall C i ∩ pebbleBall C j) = 0 := Iff.rfl

/-- Pairwise disjoint pebble balls have zero-measure pairwise overlaps. -/
theorem PairwiseDisjointBalls.pairwiseNullOverlapBalls {ι : Type*} {C : PebbleClump ι}
    (h : PairwiseDisjointBalls C) : PairwiseNullOverlapBalls C := fun _ _ hij ↦ by
  rw [(h hij).inter_eq, measure_empty]

/-- Predicate stating that every triple intersection of distinct pebbles has zero volume. -/
def PairwiseNullTripleOverlap {ι : Type*} (C : PebbleClump ι) : Prop :=
  ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k →
    MeasureTheory.volume (pebbleBall C i ∩ pebbleBall C j ∩ pebbleBall C k) = 0

/-- Definitional unfolding of `PairwiseNullTripleOverlap`. -/
theorem pairwiseNullTripleOverlap_def {ι : Type*} (C : PebbleClump ι) :
    PairwiseNullTripleOverlap C =
      ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k →
        MeasureTheory.volume (pebbleBall C i ∩ pebbleBall C j ∩ pebbleBall C k) = 0 := rfl

/-- Equivalence unfolding of `PairwiseNullTripleOverlap`. -/
@[simp, grind =] theorem pairwiseNullTripleOverlap_iff {ι : Type*} {C : PebbleClump ι} :
    PairwiseNullTripleOverlap C ↔
      ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k →
        MeasureTheory.volume (pebbleBall C i ∩ pebbleBall C j ∩ pebbleBall C k) = 0 := Iff.rfl

/-- Pairwise null-overlapping pebbles trivially have null triple overlaps. -/
theorem PairwiseNullOverlapBalls.pairwiseNullTripleOverlap {ι : Type*} {C : PebbleClump ι}
    (h : PairwiseNullOverlapBalls C) : PairwiseNullTripleOverlap C := fun _ _ _ hij _ _ ↦
  measure_mono_null Set.inter_subset_left (h hij)

end ClumpBasics

section RigidDegreesOfFreedom

private lemma finite_infinitesimalRigidMotion_fin_three :
    Module.Finite ℝ
      (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) := by
  have : Module.Finite ℝ
      (EuclideanGeometry.skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin 3))) :=
    Module.Finite.equiv ((Matrix.skewStrictUpperLinearEquiv (Fin 3)).symm.trans
      (EuclideanGeometry.skewSymmetricLinearEquivSkewAdjointMatrix 3).symm)
  exact Module.Finite.equiv
    (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin 3))).symm

private lemma free_infinitesimalRigidMotion_fin_three :
    Module.Free ℝ
      (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) := by
  have : Module.Free ℝ
      (EuclideanGeometry.skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin 3))) :=
    Module.Free.of_equiv ((Matrix.skewStrictUpperLinearEquiv (Fin 3)).symm.trans
      (EuclideanGeometry.skewSymmetricLinearEquivSkewAdjointMatrix 3).symm)
  exact Module.Free.of_equiv
    (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin 3))).symm

/-- A rigid body in $\mathbb{R}^3$ possesses `6` infinitesimal degrees of freedom. -/
theorem finrank_infinitesimalRigidMotion_fin_three :
    Module.finrank ℝ
      (EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) = 6 := by
  simpa using EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule 3

/-- Unconstrained motions of `N` rigid particles in $\mathbb{R}^3$ have dimension `6 * N`. -/
theorem finrank_unconstrained_clumpMotions (N : ℕ) :
    Module.finrank ℝ
      (Fin N → EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) =
      6 * N := by
  have := free_infinitesimalRigidMotion_fin_three
  have := finite_infinitesimalRigidMotion_fin_three
  rw [Module.finrank_pi_fintype, finrank_infinitesimalRigidMotion_fin_three, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Diagonal embedding of a single 3D clump rigid motion into the `N`-pebble motion space. -/
noncomputable def clumpDiagMotion (N : ℕ) :
    EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      (Fin N → EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)))
    where
  toFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `clumpDiagMotion`. -/
theorem clumpDiagMotion_def (N : ℕ) :
    (clumpDiagMotion N :
      EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)) →
        (Fin N →
          EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)))) =
      fun v _ ↦ v := rfl

/-- Evaluation of `clumpDiagMotion` at pebble index `i`. -/
@[simp, grind =]
theorem clumpDiagMotion_apply (N : ℕ)
    (v : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)))
    (i : Fin N) :
    clumpDiagMotion N v i = v := rfl

/-- For `1 ≤ N`, the diagonal rigid-clump subspace has dimension `6`. -/
theorem finrank_range_clumpDiagMotion {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (LinearMap.range (clumpDiagMotion N)) = 6 := by
  have hinj : Function.Injective (clumpDiagMotion N) := fun _ _ huv ↦ congrFun huv ⟨0, hN⟩
  rw [← (LinearEquiv.ofInjective (clumpDiagMotion N) hinj).finrank_eq,
    finrank_infinitesimalRigidMotion_fin_three]

/-- Relative-motion constraint map measuring deviations `u (j + 1) - u 0` from reference
pebble `0` in an `N`-pebble clump (`1 ≤ N`). -/
noncomputable def clumpRelMotionConstraint (N : ℕ) (hN : 1 ≤ N) :
    (Fin N → EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) →ₗ[ℝ]
      (Fin (N - 1) →
        EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) where
  toFun u j := u ⟨j.1 + 1, by omega⟩ - u ⟨0, hN⟩
  map_add' _ _ := by ext1 _; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by ext1 _; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- Definitional unfolding of `clumpRelMotionConstraint`. -/
theorem clumpRelMotionConstraint_def (N : ℕ) (hN : 1 ≤ N) :
    (clumpRelMotionConstraint N hN :
      (Fin N → EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) →
        (Fin (N - 1) →
          EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)))) =
      fun u j ↦ u ⟨j.1 + 1, by omega⟩ - u ⟨0, hN⟩ := rfl

/-- Evaluation of `clumpRelMotionConstraint` at relative index `j`. -/
@[simp, grind =]
theorem clumpRelMotionConstraint_apply (N : ℕ) (hN : 1 ≤ N)
    (u : Fin N → EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3)))
    (j : Fin (N - 1)) :
    clumpRelMotionConstraint N hN u j = u ⟨j.1 + 1, by omega⟩ - u ⟨0, hN⟩ := rfl

/-- The kernel of `clumpRelMotionConstraint` equals `LinearMap.range (clumpDiagMotion N)`. -/
theorem ker_clumpRelMotionConstraint (N : ℕ) (hN : 1 ≤ N) :
    LinearMap.ker (clumpRelMotionConstraint N hN) = LinearMap.range (clumpDiagMotion N) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hu
    refine ⟨u ⟨0, hN⟩, funext fun i ↦ ?_⟩
    by_cases hi : i.1 = 0
    · rw [show i = ⟨0, hN⟩ from Fin.ext hi, clumpDiagMotion_apply]
    · have hsub := congrFun hu ⟨i.1 - 1, by omega⟩
      rw [Pi.zero_apply, clumpRelMotionConstraint_apply, sub_eq_zero] at hsub
      rw [show (⟨(⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1, by omega⟩ : Fin N) = i from
        Fin.ext (by dsimp; omega)] at hsub
      exact hsub.symm
  · rintro ⟨v, rfl⟩; ext1 j; simp

/-- The relative-motion constraint map is surjective onto `Fin (N - 1) → R₃`. -/
theorem surjective_clumpRelMotionConstraint (N : ℕ) (hN : 1 ≤ N) :
    Function.Surjective (clumpRelMotionConstraint N hN) := by
  intro w
  refine ⟨fun i ↦ if hi : i.1 = 0 then 0 else w ⟨i.1 - 1, by omega⟩, ?_⟩
  ext1 j; simp [clumpRelMotionConstraint_apply]

/-- The constraint image space has dimension `6 * (N - 1)`. -/
theorem finrank_range_clumpRelMotionConstraint (N : ℕ) (hN : 1 ≤ N) :
    Module.finrank ℝ (LinearMap.range (clumpRelMotionConstraint N hN)) = 6 * (N - 1) := by
  rw [LinearMap.range_eq_top.mpr (surjective_clumpRelMotionConstraint N hN), finrank_top,
    finrank_unconstrained_clumpMotions]

/-- Eliminating rigid-clump motions imposes `6 * (N - 1)` linear constraints on `N` pebbles. -/
theorem finrank_quotient_clumpDiagMotion {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ
      ((Fin N → EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 3))) ⧸
        LinearMap.range (clumpDiagMotion N)) = 6 * (N - 1) := by
  let e := (clumpRelMotionConstraint N hN).quotKerEquivOfSurjective
    (surjective_clumpRelMotionConstraint N hN)
  rw [← ker_clumpRelMotionConstraint N hN, e.finrank_eq, finrank_unconstrained_clumpMotions]

private lemma norm_sq_sub_eq_gram (u v w : EuclideanSpace ℝ (Fin 3)) :
    ‖u - v‖ ^ 2 = (u - w).ofLp ⬝ᵥ (u - w).ofLp -
      2 * ((u - w).ofLp ⬝ᵥ (v - w).ofLp) + (v - w).ofLp ⬝ᵥ (v - w).ofLp := by
  have hdiff : u - v = (u - w) - (v - w) := by abel
  rw [hdiff, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, dotProduct, Fin.sum_univ_three]; ring

/-- If relative positions `c t i - x_c t` satisfy `Dynamics.IsRigidMotion`, then pairwise
Euclidean distances between pebbles stay constant over all time `t`. -/
theorem dist_const_of_isRigidMotion_sub {ι : Type*}
    (c : ℝ → ι → EuclideanSpace ℝ (Fin 3)) (x_c : ℝ → EuclideanSpace ℝ (Fin 3))
    (hrig : Dynamics.IsRigidMotion (fun t i ↦ (c t i - x_c t).ofLp))
    (s t : ℝ) (i j : ι) :
    dist (c s i) (c s j) = dist (c t i) (c t j) := by
  have hgram := Dynamics.isRigidMotion_iff.mp hrig s t
  have hsq : ‖c s i - c s j‖ ^ 2 = ‖c t i - c t j‖ ^ 2 := by
    rw [norm_sq_sub_eq_gram (c s i) (c s j) (x_c s), norm_sq_sub_eq_gram (c t i) (c t j) (x_c t),
      hgram i i, hgram i j, hgram j j]
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Prescribed rigid-body evolution `c t i = x_c t + R t *ᵥ q₀ i` with `R t ∈ SO(3)` induces a
`Dynamics.IsRigidMotion` on relative positions `c t i - x_c t`. -/
theorem isRigidMotion_rel_of_specialOrthogonal {ι : Type*}
    (x_c : ℝ → EuclideanSpace ℝ (Fin 3)) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q₀ : ι → EuclideanSpace ℝ (Fin 3)) :
    let c : ℝ → ι → EuclideanSpace ℝ (Fin 3) :=
      fun t i ↦ x_c t + WithLp.toLp 2 (R t *ᵥ (q₀ i).ofLp)
    Dynamics.IsRigidMotion (fun t i ↦ (c t i - x_c t).ofLp) := by
  intro c
  rw [Dynamics.isRigidMotion_def]
  have heq : (fun t i ↦ (c t i - x_c t).ofLp) = fun t i ↦ R t *ᵥ (q₀ i).ofLp := by
    ext t i a; simp [c]
  rw [heq]
  exact Dynamics.isRigidMotionOn_of_orthogonal (fun t _ ↦ (hSO t).1) (fun i ↦ (q₀ i).ofLp)

/-- Under a rigid-body trajectory `q t i = x_c t + R t *ᵥ q₀ i` with `R t ∈ SO(3)`, every
pairwise inter-pebble distance equals its reference distance `dist (q₀ i) (q₀ j)`. -/
theorem dist_const_of_specialOrthogonal_motion {ι : Type*}
    (x_c : ℝ → EuclideanSpace ℝ (Fin 3)) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q₀ : ι → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : ι) :
    let q : ℝ → ι → EuclideanSpace ℝ (Fin 3) :=
      fun s k ↦ x_c s + WithLp.toLp 2 (R s *ᵥ (q₀ k).ofLp)
    dist (q t i) (q t j) = dist (q₀ i) (q₀ j) := by
  intro q
  have hRt : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO t).1
  have hdiff : (q t i - q t j).ofLp = R t *ᵥ (q₀ i - q₀ j).ofLp := by
    ext a; simp [q, Matrix.mulVec_sub]
  have hsq : ‖q t i - q t j‖ ^ 2 = ‖q₀ i - q₀ j‖ ^ 2 := by
    have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rw [hnorm_eq, hnorm_eq, hdiff, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hRt, Matrix.one_mulVec]
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end RigidDegreesOfFreedom

/-! ### 2. Clump / Pebble / Sphere role partition -/

section ParticleRoles

/-- Role of a particle instance in the clump simulation hierarchy. -/
inductive ParticleRole : Type | clump | pebble | sphere deriving DecidableEq, Repr

/-- Boolean pair `(isClump, isPebble)` encoding a `ParticleRole`. -/
def roleFlags : ParticleRole → Bool × Bool
  | .clump => (true, false) | .pebble => (false, true) | .sphere => (false, false)

/-- Definitional unfolding of `roleFlags` on `.clump`. -/
@[simp, grind =] theorem roleFlags_clump : roleFlags .clump = (true, false) := rfl

/-- Definitional unfolding of `roleFlags` on `.pebble`. -/
@[simp, grind =] theorem roleFlags_pebble : roleFlags .pebble = (false, true) := rfl

/-- Definitional unfolding of `roleFlags` on `.sphere`. -/
@[simp, grind =] theorem roleFlags_sphere : roleFlags .sphere = (false, false) := rfl

/-- No `ParticleRole` maps to the excluded `(true, true)` flag pair. -/
theorem roleFlags_ne_true_true (r : ParticleRole) :
    ¬ ((roleFlags r).1 = true ∧ (roleFlags r).2 = true) := by cases r <;> decide

/-- Equivalence between `ParticleRole` and valid `(isClump, isPebble)` flag pairs. -/
def particleRoleEquivFlags :
    ParticleRole ≃ {p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true)} where
  toFun r := ⟨roleFlags r, roleFlags_ne_true_true r⟩
  invFun p := match p with
    | ⟨(true, false), _⟩ => .clump | ⟨(false, true), _⟩ => .pebble
    | ⟨(false, false), _⟩ => .sphere | ⟨(true, true), hp⟩ => False.elim (hp ⟨rfl, rfl⟩)
  left_inv r := by cases r <;> rfl
  right_inv p := by
    rcases p with ⟨⟨b₁, b₂⟩, hp⟩
    cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hp ⟨rfl, rfl⟩)

/-- Definitional unfolding of `particleRoleEquivFlags`. -/
theorem particleRoleEquivFlags_def (r : ParticleRole) :
    (particleRoleEquivFlags r : Bool × Bool) = roleFlags r := rfl

/-- Forward application of `particleRoleEquivFlags`. -/
@[simp, grind =] theorem particleRoleEquivFlags_apply (r : ParticleRole) :
    (particleRoleEquivFlags r).1 = roleFlags r := rfl

/-- Inverse of `particleRoleEquivFlags` on `(true, false)`. -/
@[simp, grind =] theorem particleRoleEquivFlags_symm_clump
    (h : ¬ ((true : Bool) = true ∧ false = true)) :
    particleRoleEquivFlags.symm ⟨(true, false), h⟩ = .clump := rfl

/-- Inverse of `particleRoleEquivFlags` on `(false, true)`. -/
@[simp, grind =] theorem particleRoleEquivFlags_symm_pebble
    (h : ¬ ((false : Bool) = true ∧ true = true)) :
    particleRoleEquivFlags.symm ⟨(false, true), h⟩ = .pebble := rfl

/-- Inverse of `particleRoleEquivFlags` on `(false, false)`. -/
@[simp, grind =] theorem particleRoleEquivFlags_symm_sphere
    (h : ¬ ((false : Bool) = true ∧ false = true)) :
    particleRoleEquivFlags.symm ⟨(false, false), h⟩ = .sphere := rfl

end ParticleRoles

/-! ### 3. Non-overlapping pebble summation and Steiner's theorem -/

section NonOverlappingSummation

/-- Total clump mass obtained by summing spherical pebble masses `pebbleMass C j`. -/
noncomputable def pebbleClumpMass {ι : Type*} [Fintype ι] (C : PebbleClump ι) : ℝ :=
  ∑ j : ι, pebbleMass C j

/-- Definitional unfolding of `pebbleClumpMass`. -/
theorem pebbleClumpMass_def {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    pebbleClumpMass C = ∑ j : ι, pebbleMass C j := rfl

/-- Clump first moment obtained by summing `pebbleMass C j • C.center j`. -/
noncomputable def pebbleClumpFirstMoment {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    EuclideanSpace ℝ (Fin 3) := ∑ j : ι, pebbleMass C j • C.center j

/-- Definitional unfolding of `pebbleClumpFirstMoment`. -/
theorem pebbleClumpFirstMoment_def {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    pebbleClumpFirstMoment C = ∑ j : ι, pebbleMass C j • C.center j := rfl

/-- Coordinate `a` of `pebbleClumpFirstMoment C`. -/
@[simp, grind =] theorem pebbleClumpFirstMoment_apply {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (a : Fin 3) :
    pebbleClumpFirstMoment C a = ∑ j : ι, pebbleMass C j * C.center j a := by
  simp [pebbleClumpFirstMoment_def, Finset.sum_apply]

/-- Clump center of mass `(pebbleClumpMass C)⁻¹ • pebbleClumpFirstMoment C`. -/
noncomputable def pebbleClumpCOM {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    EuclideanSpace ℝ (Fin 3) := (pebbleClumpMass C)⁻¹ • pebbleClumpFirstMoment C

/-- Definitional unfolding of `pebbleClumpCOM`. -/
theorem pebbleClumpCOM_def {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    pebbleClumpCOM C = (pebbleClumpMass C)⁻¹ • pebbleClumpFirstMoment C := rfl

/-- Coordinate `a` of `pebbleClumpCOM C`. -/
@[simp, grind =] theorem pebbleClumpCOM_apply {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (a : Fin 3) :
    pebbleClumpCOM C a = (pebbleClumpMass C)⁻¹ * pebbleClumpFirstMoment C a := by
  simp [pebbleClumpCOM_def]

/-- Center of pebble `j` shifted to the clump center of mass `pebbleClumpCOM C`. -/
noncomputable def pebbleShiftedCenter {ι : Type*} [Fintype ι] (C : PebbleClump ι) (j : ι) :
    EuclideanSpace ℝ (Fin 3) := C.center j - pebbleClumpCOM C

/-- Definitional unfolding of `pebbleShiftedCenter`. -/
theorem pebbleShiftedCenter_def {ι : Type*} [Fintype ι] (C : PebbleClump ι) (j : ι) :
    pebbleShiftedCenter C j = C.center j - pebbleClumpCOM C := rfl

/-- Coordinate `a` of `pebbleShiftedCenter C j`. -/
@[simp, grind =] theorem pebbleShiftedCenter_apply {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (j : ι) (a : Fin 3) :
    pebbleShiftedCenter C j a = C.center j a - pebbleClumpCOM C a := rfl

/-- Inertia tensor of pebble `j` about `pebbleClumpCOM C`, combining central inertia
$\frac{2}{5} m_j r_j^2 I_3$ and parallel-axis Steiner shift. -/
noncomputable def pebbleLocalInertia {ι : Type*} [Fintype ι] (C : PebbleClump ι) (j : ι) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let m := pebbleMass C j; let r := C.radius j; let q := pebbleShiftedCenter C j
  let x := q 0; let y := q 1; let z := q 2
  m • Matrix.of
    ![![(2 / 5 : ℝ) * r ^ 2 + y ^ 2 + z ^ 2, -x * y, -x * z],
      ![-x * y, (2 / 5 : ℝ) * r ^ 2 + x ^ 2 + z ^ 2, -y * z],
      ![-x * z, -y * z, (2 / 5 : ℝ) * r ^ 2 + x ^ 2 + y ^ 2]]

/-- Definitional unfolding of `pebbleLocalInertia`. -/
theorem pebbleLocalInertia_def {ι : Type*} [Fintype ι] (C : PebbleClump ι) (j : ι) :
    pebbleLocalInertia C j =
      let m := pebbleMass C j; let r := C.radius j; let q := pebbleShiftedCenter C j
      let x := q 0; let y := q 1; let z := q 2
      m • Matrix.of
        ![![(2 / 5 : ℝ) * r ^ 2 + y ^ 2 + z ^ 2, -x * y, -x * z],
          ![-x * y, (2 / 5 : ℝ) * r ^ 2 + x ^ 2 + z ^ 2, -y * z],
          ![-x * z, -y * z, (2 / 5 : ℝ) * r ^ 2 + x ^ 2 + y ^ 2]] := rfl

/-- Entry `(a, b)` of `pebbleLocalInertia C j`. -/
@[simp, grind =] theorem pebbleLocalInertia_apply {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (j : ι) (a b : Fin 3) :
    pebbleLocalInertia C j a b =
      (if a = b then (2 / 5 : ℝ) * pebbleMass C j * C.radius j ^ 2 else 0) +
        Dynamics.pointInertiaMatrix (pebbleMass C j) (pebbleShiftedCenter C j).ofLp a b := by
  fin_cases a <;> fin_cases b <;>
    simp [pebbleLocalInertia_def, Dynamics.pointInertiaMatrix_apply, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Matrix identity equating `pebbleLocalInertia C j` with $\frac{2}{5} m_j r_j^2 I_3$ plus
`Dynamics.pointInertiaMatrix`. -/
theorem pebbleLocalInertia_eq_ball_plus_point {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (j : ι) :
    pebbleLocalInertia C j =
      ((2 / 5 : ℝ) * pebbleMass C j * C.radius j ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Dynamics.pointInertiaMatrix (pebbleMass C j) (pebbleShiftedCenter C j).ofLp := by
  ext a b; by_cases hab : a = b <;> simp [hab]

/-- Clump inertia tensor about `pebbleClumpCOM C` obtained by summing `pebbleLocalInertia C j`. -/
noncomputable def pebbleClumpInertiaMatrix {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    Matrix (Fin 3) (Fin 3) ℝ := ∑ j : ι, pebbleLocalInertia C j

/-- Definitional unfolding of `pebbleClumpInertiaMatrix`. -/
theorem pebbleClumpInertiaMatrix_def {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    pebbleClumpInertiaMatrix C = ∑ j : ι, pebbleLocalInertia C j := rfl

/-- Entry `(a, b)` of `pebbleClumpInertiaMatrix C`. -/
@[simp, grind =] theorem pebbleClumpInertiaMatrix_apply {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (a b : Fin 3) :
    pebbleClumpInertiaMatrix C a b = ∑ j : ι, pebbleLocalInertia C j a b := by
  simp only [pebbleClumpInertiaMatrix_def, Matrix.sum_apply]

/-- Two pebbles with `C.radius i + C.radius j ≤ dist (C.center i) (C.center j)` are disjoint. -/
theorem disjoint_pebbleBall_of_add_le_dist {ι : Type*} (C : PebbleClump ι) {i j : ι}
    (hsep : C.radius i + C.radius j ≤ dist (C.center i) (C.center j)) :
    Disjoint (pebbleBall C i) (pebbleBall C j) := by
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  have htri : dist (C.center i) (C.center j) ≤
      dist x (C.center i) + dist x (C.center j) := by
    simpa [dist_comm] using dist_triangle (C.center i) x (C.center j)
  linarith [mem_pebbleBall_iff C i x |>.mp hxi, mem_pebbleBall_iff C j x |>.mp hxj]

/-- Separation criterion for `PairwiseDisjointBalls`. -/
theorem pairwiseDisjointBalls_of_add_le_dist {ι : Type*} (C : PebbleClump ι)
    (hsep : ∀ ⦃i j : ι⦄, i ≠ j → C.radius i + C.radius j ≤ dist (C.center i) (C.center j)) :
    PairwiseDisjointBalls C := fun _ _ hij ↦ disjoint_pebbleBall_of_add_le_dist C (hsep hij)

/-- Separation criterion for `PairwiseNullOverlapBalls`. -/
theorem pairwiseNullOverlapBalls_of_add_le_dist {ι : Type*} (C : PebbleClump ι)
    (hsep : ∀ ⦃i j : ι⦄, i ≠ j → C.radius i + C.radius j ≤ dist (C.center i) (C.center j)) :
    PairwiseNullOverlapBalls C :=
  (pairwiseDisjointBalls_of_add_le_dist C hsep).pairwiseNullOverlapBalls

private lemma integrableOn_norm_sub_sq_ball (c q : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - q‖ ^ 2) (Metric.ball c r) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_ball (x := c) (r := r)).subset_closedBall 0
  exact (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR

private lemma integrableOn_id_ball (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IntegrableOn id (Metric.ball c r) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_ball (x := c) (r := r)).subset_closedBall 0
  exact (continuous_id.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR

private lemma ball_volume_real_pos (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    0 < MeasureTheory.volume.real (Metric.ball c r) := by
  have hm : 0 < Dynamics.setMass 1 (Metric.ball c r) := by
    rw [Dynamics.setMass_ball 1 c hr.le, Dynamics.ballMass_def]; positivity
  rw [Dynamics.setMass_def, one_mul] at hm; exact hm

private lemma setFirstMoment_ball (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    Dynamics.setFirstMoment ρ (Metric.ball c r) = Dynamics.ballMass ρ r • c := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Dynamics.ballMass_def]
  rw [← Dynamics.setMass_smul_setCOM ρ (ball_volume_real_pos c hr_pos).ne',
    Dynamics.setMass_ball ρ c hr_pos.le, Dynamics.setCOM_ball c hr_pos]

private lemma setInertiaTensorAbout_ball_eq (ρ : ℝ) (c q : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 ≤ r) :
    Dynamics.setInertiaTensorAbout ρ (Metric.ball c r) q =
      ((2 / 5 : ℝ) * Dynamics.ballMass ρ r * r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Dynamics.pointInertiaMatrix (Dynamics.ballMass ρ r) (c - q).ofLp := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Dynamics.ballMass_def]
  have hInt : IntegrableOn (fun x ↦ ‖x‖ ^ 2) (Metric.ball c r) := by
    simpa using integrableOn_norm_sub_sq_ball c 0 r
  rw [Dynamics.setInertiaTensorAbout_steiner ρ measure_ball_lt_top.ne hInt
      (ball_volume_real_pos c hr_pos).ne' q,
    Dynamics.setCOM_ball c hr_pos, Dynamics.setInertiaTensorAbout_ball_center ρ c hr_pos.le,
    Dynamics.setMass_ball ρ c hr_pos.le]

/-- For nonnegative radii and pairwise null-disjoint pebbles, `pebbleClumpMass C` equals
`Dynamics.setMass C.ρ (clumpRegion C)`. -/
theorem pebbleClumpMass_eq_setMass {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (hr : ∀ i, 0 ≤ C.radius i) (hdisj : PairwiseNullOverlapBalls C) :
    pebbleClumpMass C = Dynamics.setMass C.ρ (clumpRegion C) := by
  rw [clumpRegion_eq_iUnion_pebbleBall,
    Dynamics.setMass_iUnion C.ρ (pebbleBall C) (fun _ ↦ measurableSet_ball)
      (fun _ ↦ measure_ball_lt_top.ne) (fun i j hij ↦ hdisj hij), pebbleClumpMass_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [pebbleBall_def, Dynamics.setMass_ball C.ρ (C.center i) (hr i), pebbleMass_apply]

/-- For nonnegative radii and pairwise null-disjoint pebbles, `pebbleClumpFirstMoment C` equals
`Dynamics.setFirstMoment C.ρ (clumpRegion C)`. -/
theorem pebbleClumpFirstMoment_eq_setFirstMoment {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (hr : ∀ i, 0 ≤ C.radius i) (hdisj : PairwiseNullOverlapBalls C) :
    pebbleClumpFirstMoment C = Dynamics.setFirstMoment C.ρ (clumpRegion C) := by
  rw [clumpRegion_eq_iUnion_pebbleBall,
    Dynamics.setFirstMoment_iUnion C.ρ (pebbleBall C) (fun _ ↦ measurableSet_ball)
      (fun i j hij ↦ hdisj hij) (fun i ↦ integrableOn_id_ball (C.center i) (C.radius i)),
    pebbleClumpFirstMoment_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [pebbleBall_def, setFirstMoment_ball C.ρ (C.center i) (hr i), pebbleMass_apply]

/-- For positive radii, nonzero density, and pairwise null-disjoint pebbles, `pebbleClumpCOM C`
equals `Dynamics.setCOM (clumpRegion C)`. -/
theorem pebbleClumpCOM_eq_setCOM {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (hρ : C.ρ ≠ 0) (hr : ∀ i, 0 < C.radius i) (hdisj : PairwiseNullOverlapBalls C) :
    pebbleClumpCOM C = Dynamics.setCOM (clumpRegion C) := by
  by_cases hι : IsEmpty ι
  · have hU : clumpRegion C = ∅ := by
      rw [clumpRegion_def, Set.iUnion_eq_empty]; intro i; exact (hι.false i).elim
    simp [pebbleClumpCOM_def, pebbleClumpMass_def, pebbleClumpFirstMoment_def, hU,
      Dynamics.setCOM_def]
  · rw [not_isEmpty_iff] at hι; obtain ⟨i₀⟩ := hι
    have hV_pos : 0 < MeasureTheory.volume.real (clumpRegion C) := by
      have hfin : MeasureTheory.volume (clumpRegion C) ≠ ⊤ := by
        rw [clumpRegion_eq_iUnion_pebbleBall]
        have hle : MeasureTheory.volume (⋃ i, pebbleBall C i) ≤
            ∑ i : ι, MeasureTheory.volume (pebbleBall C i) := by
          simpa [tsum_fintype] using measure_iUnion_le (pebbleBall C)
        exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ball_lt_top.ne) hle
      exact lt_of_lt_of_le (ball_volume_real_pos (C.center i₀) (hr i₀))
        (measureReal_mono (Set.subset_iUnion (pebbleBall C) i₀) hfin)
    rw [Dynamics.setCOM_eq_inv_mass_smul_firstMoment hρ hV_pos.ne', pebbleClumpCOM_def,
      pebbleClumpMass_eq_setMass C (fun i ↦ (hr i).le) hdisj,
      pebbleClumpFirstMoment_eq_setFirstMoment C (fun i ↦ (hr i).le) hdisj]

/-- For nonnegative radii and pairwise null-disjoint pebbles, `pebbleClumpInertiaMatrix C` equals
`Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) (pebbleClumpCOM C)`. -/
theorem pebbleClumpInertiaMatrix_eq_setInertiaTensorAbout {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (hr : ∀ i, 0 ≤ C.radius i) (hdisj : PairwiseNullOverlapBalls C) :
    pebbleClumpInertiaMatrix C =
      Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) (pebbleClumpCOM C) := by
  rw [clumpRegion_eq_iUnion_pebbleBall,
    Dynamics.setInertiaTensorAbout_iUnion C.ρ (pebbleBall C) (pebbleClumpCOM C)
      (fun _ ↦ measurableSet_ball) (fun i j hij ↦ hdisj hij)
      (fun i ↦ integrableOn_norm_sub_sq_ball (C.center i) (pebbleClumpCOM C) (C.radius i)),
    pebbleClumpInertiaMatrix_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [pebbleBall_def, setInertiaTensorAbout_ball_eq C.ρ (C.center i) (pebbleClumpCOM C) (hr i),
      pebbleLocalInertia_eq_ball_plus_point, pebbleMass_apply, pebbleShiftedCenter_def]

/-- Continuous-discrete Steiner parallel-axis theorem for a null-disjoint pebble clump about `q`. -/
theorem setInertiaTensorAbout_clumpRegion_eq_composite_steiner {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) (hr : ∀ i, 0 ≤ C.radius i) (hdisj : PairwiseNullOverlapBalls C)
    (q : EuclideanSpace ℝ (Fin 3)) :
    Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) q =
      pebbleClumpInertiaMatrix C +
        Dynamics.pointInertiaMatrix (pebbleClumpMass C) (pebbleClumpCOM C - q).ofLp := by
  rw [clumpRegion_eq_iUnion_pebbleBall,
    Dynamics.setInertiaTensorAbout_iUnion C.ρ (pebbleBall C) q
      (fun _ ↦ measurableSet_ball) (fun i j hij ↦ hdisj hij)
      (fun i ↦ integrableOn_norm_sub_sq_ball (C.center i) q (C.radius i))]
  have hterm : ∀ i : ι, Dynamics.setInertiaTensorAbout C.ρ (pebbleBall C i) q =
      ((2 / 5 : ℝ) * pebbleMass C i * C.radius i ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Dynamics.pointInertiaMatrix (pebbleMass C i) (C.center i - q).ofLp := fun i ↦ by
    rw [pebbleBall_def, setInertiaTensorAbout_ball_eq C.ρ (C.center i) q (hr i), pebbleMass_apply]
  simp_rw [hterm]
  by_cases hM : pebbleClumpMass C = 0
  · have hbal : ∑ i : ι, pebbleMass C i • ((C.center i).ofLp - (pebbleClumpCOM C).ofLp) = 0 := by
      have hcom0 : pebbleClumpCOM C = 0 := by rw [pebbleClumpCOM_def, hM, inv_zero, zero_smul]
      rw [hcom0]; simp only [WithLp.ofLp_zero, sub_zero]
      rcases eq_or_ne C.ρ 0 with hρ0 | hρne
      · ext a; simp [hρ0, pebbleMass_apply, Dynamics.ballMass_def, Finset.sum_apply]
      · have hsum_r : ∑ i : ι, C.radius i ^ 3 = 0 := by
          have hm' : C.ρ * ((4 / 3 : ℝ) * Real.pi * ∑ i : ι, C.radius i ^ 3) = 0 := by
            simpa [pebbleClumpMass_def, pebbleMass_apply, Dynamics.ballMass_def,
              ← Finset.mul_sum, mul_assoc] using hM
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hm').resolve_left hρne)).resolve_left
            (by positivity : (4 / 3 : ℝ) * Real.pi ≠ 0)
        have hr0 : ∀ i, C.radius i = 0 := fun i ↦ by
          have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ pow_nonneg (hr j) 3)).mp hsum_r
            i (Finset.mem_univ i)
          by_contra hne; exact absurd hi (pow_ne_zero 3 hne)
        ext a; simp [hr0, pebbleMass_apply, Dynamics.ballMass_def, Finset.sum_apply]
    have hcomp := Dynamics.composite_steiner_identity (fun i ↦ pebbleMass C i)
      (fun i ↦ (C.center i).ofLp) (fun i ↦ ((2 / 5 : ℝ) * pebbleMass C i * C.radius i ^ 2) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) (pebbleClumpCOM C).ofLp q.ofLp hbal
    rw [show ∑ i : ι, pebbleMass C i = pebbleClumpMass C from rfl] at hcomp
    simpa only [pebbleClumpInertiaMatrix_def, pebbleLocalInertia_eq_ball_plus_point,
      pebbleShiftedCenter_def, ← WithLp.ofLp_sub] using hcomp
  · have hcomp := Dynamics.composite_steiner (fun i ↦ pebbleMass C i)
      (fun i ↦ (C.center i).ofLp) (fun i ↦ ((2 / 5 : ℝ) * pebbleMass C i * C.radius i ^ 2) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) q.ofLp hM
    have hcom_eq : (∑ i : ι, pebbleMass C i)⁻¹ • ∑ i : ι, pebbleMass C i • (C.center i).ofLp =
        (pebbleClumpCOM C).ofLp := by
      ext a; simp [pebbleClumpCOM_def, pebbleClumpMass_def, Finset.sum_apply]
    dsimp only at hcomp; rw [hcom_eq] at hcomp
    simpa only [pebbleClumpInertiaMatrix_def, pebbleLocalInertia_eq_ball_plus_point,
      pebbleShiftedCenter_def, ← WithLp.ofLp_sub, pebbleClumpMass_def] using hcomp

end NonOverlappingSummation

/-! ### 4. Pairwise-overlap inclusion-exclusion and spherical-cap lens volume -/

section InclusionExclusionAndLens

private lemma set_indicator_eq_sub_pair_of_no_triple {α E ι : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup E] (S : ι → Set α) (f : α → E) {x : α}
    (hno3 : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ¬ (x ∈ S i ∧ x ∈ S j ∧ x ∈ S k)) :
    (⋃ i, S i).indicator f x =
      (∑ i : ι, (S i).indicator f x) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x := by
  classical
  let A : Finset ι := Finset.univ.filter (fun i ↦ x ∈ S i)
  have hmemA : ∀ i : ι, i ∈ A ↔ x ∈ S i := fun i ↦ by simp [A]
  have hsum1 : ∑ i : ι, (S i).indicator f x = A.card • f x := by
    have h1 : ∀ i : ι, (S i).indicator f x = if i ∈ A then f x else 0 := fun i ↦ by
      by_cases hi : x ∈ S i
      · simp [Set.indicator_of_mem hi, (hmemA i).mpr hi]
      · simp [Set.indicator_of_notMem hi, mt (hmemA i).mp hi]
    simp_rw [h1, ← Finset.sum_filter]; simp
  have hcard_le : A.card ≤ 2 := by
    by_contra hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hgt)
    exact hno3 i j k hij hik hjk ⟨(hmemA i).mp hi, (hmemA j).mp hj, (hmemA k).mp hk⟩
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with h0 | h1 | h2
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    have hni : ∀ i, x ∉ S i := fun i hi ↦ by have : i ∈ A := (hmemA i).mpr hi; simp [hA0] at this
    have hnot : x ∉ ⋃ i, S i := by simpa [Set.mem_iUnion] using hni
    have hsum2 : ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x =
        0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hsub : x ∉ S i ∩ S j := fun hx ↦ hni i hx.1
      exact Set.indicator_of_notMem hsub f
    rw [Set.indicator_of_notMem hnot, hsum1, h0, zero_smul, hsum2, sub_zero]
  · obtain ⟨i₀, hA1⟩ := Finset.card_eq_one.mp h1
    have hxi₀ : x ∈ S i₀ := (hmemA i₀).mp (by rw [hA1]; simp)
    have hsum2 : ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x =
        0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      have hsub : x ∉ S i ∩ S j := fun ⟨hxi, hxj⟩ ↦ by
        have hiA := (hmemA i).mpr hxi; have hjA := (hmemA j).mpr hxj
        rw [hA1, Finset.mem_singleton] at hiA hjA
        exact (Finset.mem_filter.mp hj).2.ne (hiA.trans hjA.symm)
      exact Set.indicator_of_notMem hsub f
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i₀, hxi₀⟩), hsum1, h1, one_smul, hsum2, sub_zero]
  · obtain ⟨i₀, j₀, hij_ne, hA2⟩ := Finset.card_eq_two.mp h2
    let p := min i₀ j₀; let q := max i₀ j₀
    have hpq : p < q := min_lt_max.mpr hij_ne
    have hA2' : A = {p, q} := by
      rcases lt_or_gt_of_ne hij_ne with h | h
      · simp [p, q, h.le, hA2]
      · simp [p, q, h.le, hA2, Finset.pair_comm]
    have hxp : x ∈ S p := (hmemA p).mp (by rw [hA2']; simp)
    have hxq : x ∈ S q := (hmemA q).mp (by rw [hA2']; simp)
    have hsum2 : ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x =
        f x := by
      have hterm : ∀ i : ι, ∀ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (S i ∩ S j).indicator f x = if i = p ∧ j = q then f x else 0 := fun i j hj ↦ by
        have hij' : i < j := (Finset.mem_filter.mp hj).2
        by_cases hcond : i = p ∧ j = q
        · rcases hcond with ⟨rfl, rfl⟩
          have hmem_pq : x ∈ S p ∩ S q := ⟨hxp, hxq⟩
          rw [Set.indicator_of_mem hmem_pq]
          simp
        · simp only [hcond, ↓reduceIte]
          have hsub : x ∉ S i ∩ S j := fun ⟨hxi, hxj⟩ ↦ by
            have hiA := (hmemA i).mpr hxi; have hjA := (hmemA j).mpr hxj
            rw [hA2', Finset.mem_insert, Finset.mem_singleton] at hiA hjA
            rcases hiA with rfl | rfl <;> rcases hjA with rfl | rfl
            · exact hij'.false
            · exact hcond ⟨rfl, rfl⟩
            · exact (hpq.trans hij').false
            · exact hij'.false
          exact Set.indicator_of_notMem hsub f
      have houter : ∀ i : ι,
          (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x) =
            if i = p then f x else 0 := fun i ↦ by
        rw [Finset.sum_congr rfl (hterm i)]
        by_cases hi0 : i = p
        · subst hi0; simp [Finset.sum_ite_eq', hpq]
        · simp [hi0]
      rw [Finset.sum_congr rfl fun i _ ↦ houter i]; simp
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨p, hxp⟩), hsum1, h2, two_smul, hsum2,
      add_sub_cancel_right]

private lemma setIntegral_iUnion_eq_sub_pair_inter {E ι : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → E)
    (hmeas : ∀ i, MeasurableSet (S i)) (hInt : ∀ i, IntegrableOn f (S i))
    (h3 : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → MeasureTheory.volume (S i ∩ S j ∩ S k) = 0) :
    ∫ x in ⋃ i, S i, f x =
      (∑ i : ι, ∫ x in S i, f x) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ∫ x in S i ∩ S j, f x := by
  let bad : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ (i : ι) (j : ι) (k : ι) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k), S i ∩ S j ∩ S k
  have hbad : MeasureTheory.volume bad = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦
      measure_iUnion_null fun hij ↦ measure_iUnion_null fun hik ↦
        measure_iUnion_null fun hjk ↦ h3 i j k hij hik hjk
  have hae : (fun x ↦ (⋃ i, S i).indicator f x) =ᵐ[MeasureTheory.volume]
      fun x ↦ (∑ i : ι, (S i).indicator f x) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with x hx
    refine set_indicator_eq_sub_pair_of_no_triple S f fun i j k hij hik hjk ⟨hxi, hxj, hxk⟩ ↦ ?_
    exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k,
      Set.mem_iUnion.mpr ⟨hij, Set.mem_iUnion.mpr ⟨hik, Set.mem_iUnion.mpr ⟨hjk,
        ⟨⟨hxi, hxj⟩, hxk⟩⟩⟩⟩⟩⟩⟩)
  have hInt1 : ∀ i, Integrable ((S i).indicator f) :=
    fun i ↦ (hInt i).integrable_indicator (hmeas i)
  have hInt2 : ∀ i j, Integrable ((S i ∩ S j).indicator f) := fun i j ↦
    ((hInt i).mono_set Set.inter_subset_left).integrable_indicator ((hmeas i).inter (hmeas j))
  calc
    ∫ x in ⋃ i, S i, f x = ∫ x, (⋃ i, S i).indicator f x :=
      (integral_indicator (MeasurableSet.iUnion hmeas)).symm
    _ = ∫ x, (∑ i : ι, (S i).indicator f x) -
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x :=
      integral_congr_ae hae
    _ = (∫ x, ∑ i : ι, (S i).indicator f x) -
          ∫ x, ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (S i ∩ S j).indicator f x :=
      integral_sub (integrable_finsetSum _ fun i _ ↦ hInt1 i)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt2 i j)
    _ = (∑ i : ι, ∫ x, (S i).indicator f x) -
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ∫ x, (S i ∩ S j).indicator f x := by
      congr 1
      · exact integral_finsetSum _ fun i _ ↦ hInt1 i
      · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt2 i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hInt2 i j
    _ = (∑ i : ι, ∫ x in S i, f x) -
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ∫ x in S i ∩ S j, f x := by
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (hmeas i)
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          integral_indicator ((hmeas i).inter (hmeas j))

/-- **Pairwise-overlap inclusion-exclusion for clump mass**: if triple overlaps of distinct
pebbles have measure zero and radii are nonnegative, the clump mass equals the pebble sum minus
pairwise overlap masses over `i < j`. -/
theorem setMass_clumpRegion_sub_pair_overlaps {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : PebbleClump ι) (hr : ∀ i, 0 ≤ C.radius i) (h3 : PairwiseNullTripleOverlap C) :
    Dynamics.setMass C.ρ (clumpRegion C) =
      (∑ i : ι, pebbleMass C i) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          Dynamics.setMass C.ρ (pebbleBall C i ∩ pebbleBall C j) := by
  have hint : ∀ i : ι, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) (pebbleBall C i) :=
    fun _ ↦ integrableOn_const measure_ball_lt_top.ne
  have hie := setIntegral_iUnion_eq_sub_pair_inter (pebbleBall C) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ measurableSet_ball) hint (fun i j k hij hik hjk ↦ h3 hij hik hjk)
  have hvol_eq : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      ∫ _ in S, (1 : ℝ) = MeasureTheory.volume.real S := fun S ↦ by simp [smul_eq_mul, mul_one]
  rw [clumpRegion_eq_iUnion_pebbleBall, Dynamics.setMass_def, ← hvol_eq (⋃ i, pebbleBall C i), hie,
    mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hvol_eq, ← Dynamics.setMass_def, pebbleBall_def,
      Dynamics.setMass_ball C.ρ (C.center i) (hr i), pebbleMass_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hvol_eq, ← Dynamics.setMass_def]

/-- **Pairwise-overlap inclusion-exclusion for clump first moment**: if triple overlaps of
distinct pebbles have measure zero and radii are nonnegative, the continuous first moment equals
the pebble sum minus pairwise overlap first moments over `i < j`. -/
theorem setFirstMoment_clumpRegion_sub_pair_overlaps {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : PebbleClump ι) (hr : ∀ i, 0 ≤ C.radius i) (h3 : PairwiseNullTripleOverlap C) :
    Dynamics.setFirstMoment C.ρ (clumpRegion C) =
      (∑ i : ι, pebbleMass C i • C.center i) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          Dynamics.setFirstMoment C.ρ (pebbleBall C i ∩ pebbleBall C j) := by
  have hie := setIntegral_iUnion_eq_sub_pair_inter (pebbleBall C) (fun x ↦ x)
    (fun _ ↦ measurableSet_ball) (fun i ↦ integrableOn_id_ball (C.center i) (C.radius i))
    (fun i j k hij hik hjk ↦ h3 hij hik hjk)
  rw [clumpRegion_eq_iUnion_pebbleBall, Dynamics.setFirstMoment_def, hie, smul_sub, Finset.smul_sum,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Dynamics.setFirstMoment_def, pebbleBall_def, setFirstMoment_ball C.ρ (C.center i) (hr i),
      pebbleMass_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Dynamics.setFirstMoment_def]

private lemma integrableOn_inertia_entry_ball {c q : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (a b : Fin 3) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (if a = b then ‖x - q‖ ^ 2 else 0) - (x a - q a) * (x b - q b)) (Metric.ball c r) := by
  have hnsq := integrableOn_norm_sub_sq_ball c q r
  have hprod : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x a - q a) * (x b - q b))
      (Metric.ball c r) := by
    have hmeas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x a - q a) * (x b - q b))
        (MeasureTheory.volume.restrict (Metric.ball c r)) :=
      (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.sub
        continuous_const).mul
        ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.sub
          continuous_const)).aestronglyMeasurable
    refine hnsq.mono' hmeas (.of_forall fun x ↦ ?_)
    have ha : |x a - q a| ≤ ‖x - q‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - q) a
    have hb : |x b - q b| ≤ ‖x - q‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - q) b
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm
  have hdiag : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      if a = b then ‖x - q‖ ^ 2 else 0) (Metric.ball c r) := by
    by_cases hab : a = b
    · simpa [hab] using hnsq
    · simp [hab]
  exact hdiag.sub hprod

/-- **Pairwise-overlap inclusion-exclusion for clump inertia tensor**: if triple overlaps of
distinct pebbles have measure zero, `Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) q` equals
the pebble tensor sum minus pairwise overlap tensors over `i < j`. -/
theorem setInertiaTensorAbout_clumpRegion_sub_pair_overlaps {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : PebbleClump ι) (h3 : PairwiseNullTripleOverlap C) (q : EuclideanSpace ℝ (Fin 3)) :
    Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) q =
      (∑ i : ι, Dynamics.setInertiaTensorAbout C.ρ (pebbleBall C i) q) -
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          Dynamics.setInertiaTensorAbout C.ρ (pebbleBall C i ∩ pebbleBall C j) q := by
  ext a b
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (if a = b then ‖x - q‖ ^ 2 else 0) - (x a - q a) * (x b - q b)
  have hie := setIntegral_iUnion_eq_sub_pair_inter (pebbleBall C) f
    (fun _ ↦ measurableSet_ball) (fun i ↦ integrableOn_inertia_entry_ball a b)
    (fun i j k hij hik hjk ↦ h3 hij hik hjk)
  simp only [Matrix.sub_apply, Matrix.sum_apply, clumpRegion_eq_iUnion_pebbleBall,
    Dynamics.setInertiaTensorAbout_apply]
  change C.ρ * ∫ x in ⋃ i, pebbleBall C i, f x =
    (∑ i : ι, C.ρ * ∫ x in pebbleBall C i, f x) -
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        C.ρ * ∫ x in pebbleBall C i ∩ pebbleBall C j, f x
  rw [hie, mul_sub, Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]

/-- Exact spherical-cap lens intersection volume of two spheres of radii `r₁, r₂` with center
separation `d`. -/
noncomputable def sphereLensVolume (r₁ r₂ d : ℝ) : ℝ :=
  if r₁ + r₂ ≤ d then 0
  else if d ≤ |r₁ - r₂| then (4 / 3 : ℝ) * Real.pi * (min r₁ r₂) ^ 3
  else (Real.pi / (12 * d)) * (r₁ + r₂ - d) ^ 2 *
    (d ^ 2 + 2 * d * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2)

/-- Definitional unfolding of `sphereLensVolume`. -/
theorem sphereLensVolume_def (r₁ r₂ d : ℝ) :
    sphereLensVolume r₁ r₂ d =
      if r₁ + r₂ ≤ d then 0
      else if d ≤ |r₁ - r₂| then (4 / 3 : ℝ) * Real.pi * (min r₁ r₂) ^ 3
      else (Real.pi / (12 * d)) * (r₁ + r₂ - d) ^ 2 *
        (d ^ 2 + 2 * d * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2) := rfl

/-- Evaluation of `sphereLensVolume` in the non-overlapping regime `r₁ + r₂ ≤ d`. -/
@[simp, grind =] theorem sphereLensVolume_of_add_le {r₁ r₂ d : ℝ} (h : r₁ + r₂ ≤ d) :
    sphereLensVolume r₁ r₂ d = 0 := by simp [sphereLensVolume_def, h]

/-- Evaluation of `sphereLensVolume` in the nested regime `d < r₁ + r₂` and `d ≤ |r₁ - r₂|`. -/
theorem sphereLensVolume_of_le_abs_sub {r₁ r₂ d : ℝ} (hlt : d < r₁ + r₂) (h : d ≤ |r₁ - r₂|) :
    sphereLensVolume r₁ r₂ d = (4 / 3 : ℝ) * Real.pi * (min r₁ r₂) ^ 3 := by
  simp [sphereLensVolume_def, not_le.mpr hlt, h]

/-- Evaluation of `sphereLensVolume` in the partial-overlap regime `|r₁ - r₂| < d < r₁ + r₂`. -/
theorem sphereLensVolume_of_lt_of_lt {r₁ r₂ d : ℝ} (hlo : |r₁ - r₂| < d) (hhi : d < r₁ + r₂) :
    sphereLensVolume r₁ r₂ d =
      (Real.pi / (12 * d)) * (r₁ + r₂ - d) ^ 2 *
        (d ^ 2 + 2 * d * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2) := by
  simp [sphereLensVolume_def, not_le.mpr hhi, not_le.mpr hlo]

/-- Symmetry of `sphereLensVolume` in `(r₁, r₂)`. -/
theorem sphereLensVolume_symm (r₁ r₂ d : ℝ) :
    sphereLensVolume r₁ r₂ d = sphereLensVolume r₂ r₁ d := by
  simp only [sphereLensVolume_def, add_comm r₁ r₂, abs_sub_comm r₁ r₂, min_comm r₁ r₂]
  have hsq : (r₁ - r₂) ^ 2 = (r₂ - r₁) ^ 2 := by ring
  rw [hsq]

private noncomputable def splitFirstCoord :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma measurePreserving_splitFirstCoord :
    MeasurePreserving splitFirstCoord MeasureTheory.volume MeasureTheory.volume :=
  (((MeasurePreserving.id MeasureTheory.volume).prod
    (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3))))

private lemma splitFirstCoord_symm_coord (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    splitFirstCoord.symm (t, y) 0 = t ∧
      splitFirstCoord.symm (t, y) 1 = y 0 ∧ splitFirstCoord.symm (t, y) 2 = y 1 := ⟨rfl, rfl, rfl⟩

private lemma splitFirstCoord_symm_norm_sq (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖splitFirstCoord.symm (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := splitFirstCoord_symm_coord t y
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two, h0, h1, h2]; ring

private lemma splitFirstCoord_symm_sub_norm_sq (t d : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖splitFirstCoord.symm (t, y) - d • WithLp.toLp 2 ![1, 0, 0]‖ ^ 2 =
      (t - d) ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := splitFirstCoord_symm_coord t y
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp [PiLp.sub_apply, PiLp.smul_apply, h0, h1, h2]; ring

private lemma volume_ball_inter_ball_align (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ) :
    MeasureTheory.volume (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) =
      MeasureTheory.volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩
          Metric.ball (dist c₁ c₂ • WithLp.toLp 2 ![1, 0, 0]) r₂) := by
  let v : EuclideanSpace ℝ (Fin 3) := c₂ - c₁
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have h1 : MeasureTheory.volume (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) =
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩ Metric.ball v r₂) := by
    have himg : (fun x ↦ x + (-c₁)) ⁻¹'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩ Metric.ball v r₂) =
        Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂ := by
      ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, ← sub_eq_add_neg, v,
        dist_eq_norm, sub_zero, sub_sub_sub_cancel_right]
    rw [← himg, (measurePreserving_add_right MeasureTheory.volume (-c₁)).measure_preimage
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]
  have hnorm_v : ‖v‖ = ‖dist c₁ c₂ • e₀‖ := by
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [e₀]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [norm_smul, Real.norm_of_nonneg dist_nonneg, he₀, mul_one, dist_comm, dist_eq_norm]
  let R := Submodule.reflection (ℝ ∙ (v - dist c₁ c₂ • e₀))ᗮ
  have hRv : R v = dist c₁ c₂ • e₀ := Submodule.reflection_sub hnorm_v
  have h2 :
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩ Metric.ball v r₂) =
      MeasureTheory.volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩ Metric.ball (dist c₁ c₂ • e₀) r₂) := by
    have himg : R ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩
          Metric.ball (dist c₁ c₂ • e₀) r₂) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩ Metric.ball v r₂ := by
      ext x; have hR0 : dist (R x) 0 = dist x 0 := by simp
      simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, hR0, ← hRv, R.dist_map]
    rw [← himg, R.measurePreserving.measure_preimage
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]
  exact h1.trans h2

/-- Non-overlapping case (`r₁ + r₂ ≤ dist c₁ c₂`): intersection of two balls has zero volume. -/
theorem volume_real_ball_inter_ball_of_add_le (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ}
    (h : r₁ + r₂ ≤ dist c₁ c₂) :
    MeasureTheory.volume.real (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) = 0 := by
  have hdisj : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have htri : dist c₁ c₂ ≤ dist x c₁ + dist x c₂ := by
        simpa [dist_comm] using dist_triangle c₁ x c₂
      linarith [Metric.mem_ball.mp hx₁, Metric.mem_ball.mp hx₂]
  rw [hdisj.inter_eq, measureReal_empty]

/-- Nested case (`dist c₁ c₂ ≤ |r₁ - r₂|` with `0 ≤ r₁, r₂`): intersection has volume
`(4/3) * π * (min r₁ r₂) ^ 3`. -/
theorem volume_real_ball_inter_ball_of_le_abs_sub (c₁ c₂ : EuclideanSpace ℝ (Fin 3))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h : dist c₁ c₂ ≤ |r₁ - r₂|) :
    MeasureTheory.volume.real (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) =
      (4 / 3 : ℝ) * Real.pi * (min r₁ r₂) ^ 3 := by
  rcases le_total r₁ r₂ with hle | hle
  · have hsub : Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂ := fun x hx ↦ by
      have h2 : dist c₁ c₂ ≤ r₂ - r₁ := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at h
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle x c₁ c₂)
        (by linarith [Metric.mem_ball.mp hx]))
    rw [Set.inter_eq_left.mpr hsub, ← mul_one (MeasureTheory.volume.real (Metric.ball c₁ r₁)),
      mul_comm, ← Dynamics.setMass_def, Dynamics.setMass_ball 1 c₁ hr₁, Dynamics.ballMass_def,
      min_eq_left hle, one_mul]
  · have hsub : Metric.ball c₂ r₂ ⊆ Metric.ball c₁ r₁ := fun x hx ↦ by
      have h2 : dist c₁ c₂ ≤ r₁ - r₂ := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      rw [dist_comm] at h2
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle x c₂ c₁)
        (by linarith [Metric.mem_ball.mp hx]))
    rw [Set.inter_eq_right.mpr hsub, ← mul_one (MeasureTheory.volume.real (Metric.ball c₂ r₂)),
      mul_comm, ← Dynamics.setMass_def, Dynamics.setMass_ball 1 c₂ hr₂, Dynamics.ballMass_def,
      min_eq_right hle, one_mul]

/-- Exact spherical-cap lens volume in $\mathbb{R}^3$ for two overlapping open balls satisfying
`|r₁ - r₂| < dist c₁ c₂` and `dist c₁ c₂ < r₁ + r₂`. -/
theorem volume_real_ball_inter_ball_of_lt_of_lt (c₁ c₂ : EuclideanSpace ℝ (Fin 3))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hlo : |r₁ - r₂| < dist c₁ c₂) (hhi : dist c₁ c₂ < r₁ + r₂) :
    let d := dist c₁ c₂
    MeasureTheory.volume.real (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) =
      (Real.pi / (12 * d)) * (r₁ + r₂ - d) ^ 2 *
        (d ^ 2 + 2 * d * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2) := by
  intro d
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlo
  have hd_gt1 : r₂ - r₁ < d := by linarith [neg_le_abs (r₁ - r₂), hlo]
  have hd_gt2 : r₁ - r₂ < d := lt_of_le_of_lt (le_abs_self _) hlo
  let tStar : ℝ := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
  have htStar_lo : d - r₂ < tStar := by
    have hnum : 0 < (r₁ + r₂ - d) * (r₁ - r₂ + d) := mul_pos (by linarith) (by linarith)
    have hid : tStar - (d - r₂) = (r₁ + r₂ - d) * (r₁ - r₂ + d) / (2 * d) := by
      dsimp only [tStar]; field_simp; ring
    linarith [div_pos hnum (by positivity : 0 < 2 * d)]
  have htStar_hi : tStar < r₁ := by
    have hnum : 0 < (r₁ + r₂ - d) * (r₂ - r₁ + d) := mul_pos (by linarith) (by linarith)
    have hid : r₁ - tStar = (r₁ + r₂ - d) * (r₂ - r₁ + d) / (2 * d) := by
      dsimp only [tStar]; field_simp; ring
    linarith [div_pos hnum (by positivity : 0 < 2 * d)]
  have hdiff : ∀ t : ℝ, (r₁ ^ 2 - t ^ 2) - (r₂ ^ 2 - (t - d) ^ 2) = 2 * d * (tStar - t) :=
    fun t ↦ by dsimp only [tStar]; field_simp; ring
  let g₀ : ℝ → ℝ := fun t ↦ if t ≤ tStar then r₂ ^ 2 - (t - d) ^ 2 else r₁ ^ 2 - t ^ 2
  have hg₀_eq_left : ∀ t ≤ tStar, g₀ t = r₂ ^ 2 - (t - d) ^ 2 := fun t ht ↦ by simp [g₀, ht]
  have hg₀_eq_right : ∀ t, tStar ≤ t → g₀ t = r₁ ^ 2 - t ^ 2 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · simp only [g₀, le_refl, ↓reduceIte]; linarith [hdiff tStar]
    · simp [g₀, not_le.mpr hlt]
  have hg₀_nn : ∀ t ∈ Set.Ioc (d - r₂) r₁, 0 ≤ g₀ t := fun t ht ↦ by
    by_cases hts : t ≤ tStar
    · rw [hg₀_eq_left t hts]
      have h1 : d - r₂ < t := ht.1
      have h2 : t < d + r₂ := lt_of_le_of_lt ht.2 (by linarith)
      nlinarith
    · rw [hg₀_eq_right t (le_of_not_ge hts)]
      have h1 : -r₁ < t := by linarith [ht.1]
      have h2 : t ≤ r₁ := ht.2
      nlinarith
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let B₀ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 r₁ ∩ Metric.ball (d • e₀) r₂
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := splitFirstCoord.symm ⁻¹' B₀
  have hS_meas : MeasurableSet S :=
    splitFirstCoord.symm.measurable (measurableSet_ball.inter measurableSet_ball)
  have hfiber : ∀ t : ℝ, {y : EuclideanSpace ℝ (Fin 2) | (t, y) ∈ S} =
      if t ∈ Set.Ioc (d - r₂) r₁ then
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (g₀ t))
      else ∅ := fun t ↦ by
    have hmem : ∀ y : EuclideanSpace ℝ (Fin 2), (t, y) ∈ S ↔
        t ^ 2 + ‖y‖ ^ 2 < r₁ ^ 2 ∧ (t - d) ^ 2 + ‖y‖ ^ 2 < r₂ ^ 2 := fun y ↦ by
      simp only [S, Set.mem_preimage, B₀, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm,
        sub_zero]
      rw [← sq_lt_sq₀ (norm_nonneg _) hr₁.le, ← sq_lt_sq₀ (norm_nonneg _) hr₂.le,
        splitFirstCoord_symm_norm_sq, splitFirstCoord_symm_sub_norm_sq]
    by_cases ht : t ∈ Set.Ioc (d - r₂) r₁
    · simp only [ht, ↓reduceIte]
      rcases lt_or_eq_of_le ht.2 with ht_lt | ht_eq
      · have hg₀_min : g₀ t = min (r₁ ^ 2 - t ^ 2) (r₂ ^ 2 - (t - d) ^ 2) := by
          by_cases hts : t ≤ tStar
          · have : 0 ≤ 2 * d * (tStar - t) := mul_nonneg (by positivity) (by linarith)
            rw [hg₀_eq_left t hts, min_eq_right (by linarith [hdiff t])]
          · have : 2 * d * (tStar - t) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            rw [hg₀_eq_right t (le_of_not_ge hts), min_eq_left (by linarith [hdiff t])]
        have hg₀_pos : 0 < g₀ t := by
          have ha : 0 < r₁ ^ 2 - t ^ 2 := by
            have h1 : -r₁ < t := by linarith [ht.1]
            nlinarith
          have hb : 0 < r₂ ^ 2 - (t - d) ^ 2 := by
            have h1 : t < d + r₂ := lt_of_lt_of_le ht_lt (by linarith)
            have h2 : d - r₂ < t := ht.1
            nlinarith
          rw [hg₀_min]; exact lt_min ha hb
        ext y
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, hmem y]
        rw [← sq_lt_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _), Real.sq_sqrt hg₀_pos.le, hg₀_min,
          lt_min_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      · rw [ht_eq, hg₀_eq_right r₁ htStar_hi.le, sub_self, Real.sqrt_zero, Metric.ball_zero]
        ext y
        rw [Set.mem_ofPred_eq, ← ht_eq, hmem y]
        simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro h1; rw [ht_eq] at h1; linarith [sq_nonneg ‖y‖]
    · simp only [ht, ↓reduceIte]
      ext y
      simp only [Set.mem_ofPred_eq, hmem y, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      rcases lt_or_ge (d - r₂) t with hlt | hle
      · have hge : r₁ ≤ t := by by_contra hlt2; exact ht ⟨hlt, le_of_lt (lt_of_not_ge hlt2)⟩
        have hsq : r₁ ^ 2 ≤ t ^ 2 := by nlinarith
        linarith [sq_nonneg ‖y‖]
      · have hsq : r₂ ^ 2 ≤ (t - d) ^ 2 := by nlinarith [show r₂ ≤ d - t by linarith]
        linarith [sq_nonneg ‖y‖]
  have hfiber_vol : ∀ t : ℝ,
      MeasureTheory.volume {y : EuclideanSpace ℝ (Fin 2) | (t, y) ∈ S} =
        (Set.Ioc (d - r₂) r₁).indicator (fun s ↦ ENNReal.ofReal (g₀ s * Real.pi)) t := fun t ↦ by
    rw [hfiber t]
    by_cases ht : t ∈ Set.Ioc (d - r₂) r₁
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem, EuclideanSpace.volume_ball_fin_two]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hg₀_nn t ht),
        ← ENNReal.ofReal_mul (hg₀_nn t ht)]
    · simp [ht]
  have hg₀_cont : Continuous g₀ := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro t ht; change t ∈ frontier (Set.Iic tStar) at ht
    rw [frontier_Iic] at ht; subst ht; linarith [hdiff tStar]
  have hg_int : IntervalIntegrable (fun t ↦ g₀ t * Real.pi) MeasureTheory.volume (d - r₂) r₁ :=
    (hg₀_cont.mul continuous_const).intervalIntegrable _ _
  have hvol_int : MeasureTheory.volume (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) =
      ENNReal.ofReal (∫ t in (d - r₂)..r₁, g₀ t * Real.pi) := by
    rw [volume_ball_inter_ball_align,
      show Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₁ ∩
        Metric.ball (dist c₁ c₂ • WithLp.toLp 2 ![1, 0, 0]) r₂ = B₀ from rfl,
      ← measurePreserving_splitFirstCoord.symm.measure_preimage
        (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet,
      show splitFirstCoord.symm ⁻¹' B₀ = S from rfl]
    change (MeasureTheory.volume.prod MeasureTheory.volume) S = _
    rw [MeasureTheory.Measure.prod_apply hS_meas]
    change (∫⁻ t : ℝ,
      MeasureTheory.volume {y : EuclideanSpace ℝ (Fin 2) | (t, y) ∈ S}) = _
    simp_rw [hfiber_vol, lintegral_indicator measurableSet_Ioc]
    have hg_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (d - r₂) r₁)]
        (fun t ↦ g₀ t * Real.pi) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (hg₀_nn t ht) Real.pi_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hg_int) hg_nn,
      ← intervalIntegral.integral_of_le (by linarith)]
  have heval_left : ∫ t in (d - r₂)..tStar, g₀ t * Real.pi =
      Real.pi * (r₂ ^ 2 * (tStar - (d - r₂)) - ((tStar - d) ^ 3 - (-r₂) ^ 3) / 3) := by
    have hcongr : ∫ t in (d - r₂)..tStar, g₀ t * Real.pi =
        ∫ t in (d - r₂)..tStar, (r₂ ^ 2 - (t - d) ^ 2) * Real.pi :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le htStar_lo.le] at ht; rw [hg₀_eq_left t ht.2]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ r₂ ^ 2) MeasureTheory.volume (d - r₂) tStar :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (t - d) ^ 2) MeasureTheory.volume (d - r₂) tStar :=
      (continuous_id.sub continuous_const).pow 2 |>.intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_mul_const, mul_comm _ Real.pi]
    congr 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) d, integral_pow,
      show d - r₂ - d = -r₂ by ring]
    ring
  have heval_right : ∫ t in tStar..r₁, g₀ t * Real.pi =
      Real.pi * (r₁ ^ 2 * (r₁ - tStar) - (r₁ ^ 3 - tStar ^ 3) / 3) := by
    have hcongr : ∫ t in tStar..r₁, g₀ t * Real.pi =
        ∫ t in tStar..r₁, (r₁ ^ 2 - t ^ 2) * Real.pi :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le htStar_hi.le] at ht; rw [hg₀_eq_right t ht.1]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ r₁ ^ 2) MeasureTheory.volume tStar r₁ :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) MeasureTheory.volume tStar r₁ :=
      (continuous_pow 2).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_mul_const, mul_comm _ Real.pi]
    congr 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      integral_pow]
    ring
  have htotal : ∫ t in (d - r₂)..r₁, g₀ t * Real.pi =
      (Real.pi / (12 * d)) * (r₁ + r₂ - d) ^ 2 *
        (d ^ 2 + 2 * d * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun t ↦ g₀ t * Real.pi)
        ((hg₀_cont.mul continuous_const).intervalIntegrable _ _)
        ((hg₀_cont.mul continuous_const).intervalIntegrable _ _),
      heval_left, heval_right]
    dsimp only [tStar]; field_simp; ring
  have hrhs_nn : 0 ≤ (Real.pi / (12 * d)) * (r₁ + r₂ - d) ^ 2 *
      (d ^ 2 + 2 * d * (r₁ + r₂) - 3 * (r₁ - r₂) ^ 2) := by
    have hsq1 : (r₁ - r₂) ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs (r₁ - r₂)]; exact pow_le_pow_left₀ (abs_nonneg _) hlo.le 2
    have hsq2 : (r₁ - r₂) ^ 2 ≤ d * (r₁ + r₂) := by
      have h2' : |r₁ - r₂| ≤ r₁ + r₂ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (r₁ - r₂), abs_nonneg (r₁ - r₂)]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)
  rw [measureReal_def, hvol_int, htotal, ENNReal.toReal_ofReal hrhs_nn]

/-- Unified spherical-cap lens volume formula for any two open balls with `r₁, r₂ ≥ 0`. -/
theorem volume_real_ball_inter_ball_eq_sphereLensVolume (c₁ c₂ : EuclideanSpace ℝ (Fin 3))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    MeasureTheory.volume.real (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂) =
      sphereLensVolume r₁ r₂ (dist c₁ c₂) := by
  by_cases h1 : r₁ + r₂ ≤ dist c₁ c₂
  · rw [sphereLensVolume_of_add_le h1, volume_real_ball_inter_ball_of_add_le c₁ c₂ h1]
  · have hhi : dist c₁ c₂ < r₁ + r₂ := lt_of_not_ge h1
    by_cases h2 : dist c₁ c₂ ≤ |r₁ - r₂|
    · rw [sphereLensVolume_of_le_abs_sub hhi h2,
        volume_real_ball_inter_ball_of_le_abs_sub c₁ c₂ hr₁ hr₂ h2]
    · have hlo : |r₁ - r₂| < dist c₁ c₂ := lt_of_not_ge h2
      have hr₁_pos : 0 < r₁ := by
        rcases hr₁.eq_or_lt with rfl | hpos
        · exfalso; rw [zero_add] at hhi; rw [zero_sub, abs_neg, abs_of_nonneg hr₂] at hlo; linarith
        · exact hpos
      have hr₂_pos : 0 < r₂ := by
        rcases hr₂.eq_or_lt with rfl | hpos
        · exfalso; rw [add_zero] at hhi; rw [sub_zero, abs_of_nonneg hr₁] at hlo; linarith
        · exact hpos
      rw [sphereLensVolume_of_lt_of_lt hlo hhi,
        volume_real_ball_inter_ball_of_lt_of_lt c₁ c₂ hr₁_pos hr₂_pos hlo hhi]

/-- Analytical clump mass formula via pairwise spherical-cap lens subtraction when triple overlaps
of distinct pebbles have measure zero. -/
theorem setMass_clumpRegion_eq_sub_sphereLensVolume {ι : Type*} [Fintype ι] [LinearOrder ι]
    (C : PebbleClump ι) (hr : ∀ i, 0 ≤ C.radius i) (h3 : PairwiseNullTripleOverlap C) :
    Dynamics.setMass C.ρ (clumpRegion C) =
      (∑ i : ι, pebbleMass C i) -
        C.ρ * ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          sphereLensVolume (C.radius i) (C.radius j) (dist (C.center i) (C.center j)) := by
  rw [setMass_clumpRegion_sub_pair_overlaps C hr h3, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Dynamics.setMass_def, pebbleBall_def, pebbleBall_def,
      volume_real_ball_inter_ball_eq_sphereLensVolume (C.center i) (C.center j) (hr i) (hr j)]

/-- Concrete overlapping two-pebble clump of unit-density unit balls at `(0,0,0)` and `(1,0,0)`. -/
noncomputable def twoUnitOverlapClump : PebbleClump (Fin 2) where
  ρ := 1; center := ![0, WithLp.toLp 2 ![1, 0, 0]]; radius := ![1, 1]

/-- Definitional unfolding of `twoUnitOverlapClump`. -/
theorem twoUnitOverlapClump_def :
    twoUnitOverlapClump =
      { ρ := 1, center := ![0, WithLp.toLp 2 ![1, 0, 0]], radius := ![1, 1] } := rfl

/-- Density of `twoUnitOverlapClump`. -/
@[simp, grind =] theorem twoUnitOverlapClump_rho : twoUnitOverlapClump.ρ = 1 := rfl

/-- Center of pebble `0` in `twoUnitOverlapClump`. -/
@[simp, grind =] theorem twoUnitOverlapClump_center_zero : twoUnitOverlapClump.center 0 = 0 := rfl

/-- Center of pebble `1` in `twoUnitOverlapClump`. -/
@[simp, grind =] theorem twoUnitOverlapClump_center_one :
    twoUnitOverlapClump.center 1 = WithLp.toLp 2 ![1, 0, 0] := rfl

/-- Radius of pebble `0` in `twoUnitOverlapClump`. -/
@[simp, grind =] theorem twoUnitOverlapClump_radius_zero : twoUnitOverlapClump.radius 0 = 1 := rfl

/-- Radius of pebble `1` in `twoUnitOverlapClump`. -/
@[simp, grind =] theorem twoUnitOverlapClump_radius_one : twoUnitOverlapClump.radius 1 = 1 := rfl

/-- The intersection lens of `twoUnitOverlapClump` has exact positive volume `(5 / 12) * π`. -/
theorem twoUnitOverlapClump_lens_volume :
    MeasureTheory.volume.real
        (pebbleBall twoUnitOverlapClump 0 ∩ pebbleBall twoUnitOverlapClump 1) =
        (5 / 12 : ℝ) * Real.pi ∧
      0 < MeasureTheory.volume.real
        (pebbleBall twoUnitOverlapClump 0 ∩ pebbleBall twoUnitOverlapClump 1) := by
  have hdist : dist (twoUnitOverlapClump.center 0) (twoUnitOverlapClump.center 1) = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    simpa [dist_eq_norm] using (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hvol : MeasureTheory.volume.real
      (pebbleBall twoUnitOverlapClump 0 ∩ pebbleBall twoUnitOverlapClump 1) =
      (5 / 12 : ℝ) * Real.pi := by
    rw [pebbleBall_def, pebbleBall_def, twoUnitOverlapClump_radius_zero,
      twoUnitOverlapClump_radius_one,
      volume_real_ball_inter_ball_eq_sphereLensVolume _ _ zero_le_one zero_le_one, hdist,
      sphereLensVolume_of_lt_of_lt (by norm_num) (by norm_num)]
    ring
  exact ⟨hvol, hvol ▸ by positivity⟩

private lemma sum_pair_fin_two {E : Type*} [AddCommMonoid E] (f : Fin 2 → Fin 2 → E) :
    (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) = f 0 1 := by
  have h0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  rw [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]

/-- Non-additivity witness for overlapping pebbles: for `twoUnitOverlapClump`, the true clump
mass strictly differs from the naive pebble sum, and the continuous inertia tensors (both about
the origin and about `pebbleClumpCOM`) strictly differ from the naive pebble sums. -/
theorem twoUnitOverlapClump_nonadditive :
    Dynamics.setMass 1 (clumpRegion twoUnitOverlapClump) ≠
        ∑ i : Fin 2, pebbleMass twoUnitOverlapClump i ∧
      Dynamics.setInertiaTensor 1 (clumpRegion twoUnitOverlapClump) ≠
        ∑ i : Fin 2, Dynamics.setInertiaTensor 1 (pebbleBall twoUnitOverlapClump i) ∧
      Dynamics.setInertiaTensorAbout 1 (clumpRegion twoUnitOverlapClump)
          (pebbleClumpCOM twoUnitOverlapClump) ≠
        pebbleClumpInertiaMatrix twoUnitOverlapClump := by
  have hr : ∀ i : Fin 2, 0 ≤ twoUnitOverlapClump.radius i := fun i ↦ by fin_cases i <;> simp
  have h3 : PairwiseNullTripleOverlap twoUnitOverlapClump := fun i j k hij hik hjk ↦ by
    exfalso; fin_cases i <;> fin_cases j <;> fin_cases k <;> contradiction
  have hmass_ne : Dynamics.setMass 1 (clumpRegion twoUnitOverlapClump) ≠
      ∑ i : Fin 2, pebbleMass twoUnitOverlapClump i := by
    have hm := setMass_clumpRegion_sub_pair_overlaps twoUnitOverlapClump hr h3
    rw [twoUnitOverlapClump_rho, sum_pair_fin_two] at hm
    simp_rw [Dynamics.setMass_def, one_mul] at hm
    rw [twoUnitOverlapClump_lens_volume.1] at hm
    intro heq; rw [Dynamics.setMass_def, one_mul] at heq
    linarith [hm, heq, show (0 : ℝ) < (5 / 12 : ℝ) * Real.pi by positivity]
  have hsub_ball : Metric.ball (WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆
      pebbleBall twoUnitOverlapClump 0 ∩ pebbleBall twoUnitOverlapClump 1 := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    have hmid0 : dist (WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))
        (twoUnitOverlapClump.center 0) = 1 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (1 / 2 : ℝ) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
      simpa [dist_eq_norm] using (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hmid1 : dist (WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))
        (twoUnitOverlapClump.center 1) = 1 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) -
          WithLp.toLp 2 ![1, 0, 0]‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Fin.isValue]; norm_num
      simpa [dist_eq_norm] using (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    refine ⟨?_, ?_⟩
    · rw [mem_pebbleBall_iff, twoUnitOverlapClump_radius_zero]
      exact lt_of_le_of_lt (dist_triangle x _ _) (by linarith)
    · rw [mem_pebbleBall_iff, twoUnitOverlapClump_radius_one]
      exact lt_of_le_of_lt (dist_triangle x _ _) (by linarith)
  have hdiag_pos : ∀ q : EuclideanSpace ℝ (Fin 3),
      0 < Dynamics.setInertiaTensorAbout 1
        (pebbleBall twoUnitOverlapClump 0 ∩ pebbleBall twoUnitOverlapClump 1) q 0 0 := fun q ↦ by
    let cₘ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
    have h00_sub : Dynamics.setInertiaTensorAbout 1 (Metric.ball cₘ (1 / 2)) q 0 0 ≤
        Dynamics.setInertiaTensorAbout 1
          (pebbleBall twoUnitOverlapClump 0 ∩ pebbleBall twoUnitOverlapClump 1) q 0 0 := by
      rw [Dynamics.setInertiaTensorAbout_apply, Dynamics.setInertiaTensorAbout_apply, one_mul,
        one_mul]
      refine setIntegral_mono_set
        ((integrableOn_inertia_entry_ball (c := twoUnitOverlapClump.center 0) (q := q)
          (r := 1) 0 0).mono_set Set.inter_subset_left)
        ?_ (Filter.Eventually.of_forall hsub_ball)
      filter_upwards with x
      change 0 ≤ (if (0 : Fin 3) = 0 then ‖x - q‖ ^ 2 else 0) - (x 0 - q 0) * (x 0 - q 0)
      simp only [↓reduceIte]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (x 1 - q 1), sq_nonneg (x 2 - q 2)]
    have hball_pos : 0 < Dynamics.setInertiaTensorAbout 1 (Metric.ball cₘ (1 / 2)) q 0 0 := by
      rw [setInertiaTensorAbout_ball_eq 1 cₘ q (by norm_num), Matrix.add_apply,
        Dynamics.ballMass_def]
      have hpsd : 0 ≤ Dynamics.pointInertiaMatrix
          (1 * ((4 / 3 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ 3)) (cₘ - q).ofLp 0 0 :=
        (Dynamics.pointInertiaMatrix_posSemidef (by positivity) _).diag_nonneg
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
      linarith [show 0 < (2 / 5 : ℝ) * (1 * ((4 / 3 : ℝ) * Real.pi * (1 / 2 : ℝ) ^ 3)) *
        (1 / 2 : ℝ) ^ 2 by positivity, hpsd]
    exact lt_of_lt_of_le hball_pos h00_sub
  have hI0_ne : Dynamics.setInertiaTensor 1 (clumpRegion twoUnitOverlapClump) ≠
      ∑ i : Fin 2, Dynamics.setInertiaTensor 1 (pebbleBall twoUnitOverlapClump i) := by
    have hie := setInertiaTensorAbout_clumpRegion_sub_pair_overlaps twoUnitOverlapClump h3 0
    rw [twoUnitOverlapClump_rho, sum_pair_fin_two] at hie
    intro heq
    have h00 := congrFun (congrFun hie 0) 0; have heq00 := congrFun (congrFun heq 0) 0
    simp only [Dynamics.setInertiaTensor_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.sum_apply, Fin.sum_univ_two] at h00 heq00
    linarith [h00, heq00, hdiag_pos 0]
  have hIcom_ne : Dynamics.setInertiaTensorAbout 1 (clumpRegion twoUnitOverlapClump)
      (pebbleClumpCOM twoUnitOverlapClump) ≠ pebbleClumpInertiaMatrix twoUnitOverlapClump := by
    have hie := setInertiaTensorAbout_clumpRegion_sub_pair_overlaps twoUnitOverlapClump h3
      (pebbleClumpCOM twoUnitOverlapClump)
    rw [twoUnitOverlapClump_rho, sum_pair_fin_two] at hie
    have hsum_eq :
        (∑ i : Fin 2, Dynamics.setInertiaTensorAbout 1 (pebbleBall twoUnitOverlapClump i)
          (pebbleClumpCOM twoUnitOverlapClump)) = pebbleClumpInertiaMatrix twoUnitOverlapClump := by
      rw [pebbleClumpInertiaMatrix_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pebbleBall_def, setInertiaTensorAbout_ball_eq 1 (twoUnitOverlapClump.center i)
          (pebbleClumpCOM twoUnitOverlapClump) (hr i),
        pebbleLocalInertia_eq_ball_plus_point, pebbleMass_apply, twoUnitOverlapClump_rho,
        pebbleShiftedCenter_def]
    intro heq
    have h00 := congrFun (congrFun hie 0) 0; have hsum00 := congrFun (congrFun hsum_eq 0) 0
    have heq00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.sub_apply] at h00
    linarith [h00, hsum00, heq00, hdiag_pos (pebbleClumpCOM twoUnitOverlapClump)]
  exact ⟨hmass_ne, hI0_ne, hIcom_ne⟩

end InclusionExclusionAndLens

end Papers.arxiv_2310_05027
