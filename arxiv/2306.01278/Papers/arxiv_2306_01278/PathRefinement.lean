module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2306_01278.OriginGeodesics

/-!
# Multi-Point Path Refinement and Adaptive Dyadic Culling

This module formalizes uniform path discretization, two-step midpoint path refinement, initial
velocity scaling recovery, and adaptive dyadic point/velocity culling from Section 4.3 and
Supplementary Algorithms S2 and S3 of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`):

- Uniform `N`-point discretizations `mvnGeodesicUniformGrid` along `mvnGeodesicFrom` (`N ≥ 2`),
  boundary endpoints, and `PosDef` preservation.
- Two-step geodesic sub-curves `mvnTwoStepSubcurve` connecting `a_k` to `a_{k+2}` with strict
  parameter monotonicity, `IsMVNGeodesic` invariance, exact midpoint `a_{k+1}` at `s = 1 / 2`,
  initial velocity recovery `(1 / 2) (N - 1) • v₁`, and additive segment Fisher–Rao distance
  summing to `mvnOriginGeodesicDist x B`.
- Adaptive dyadic point and velocity culling `mvnCullDyadicPoints` and
  `mvnCullDyadicVelocities` (plus inductive multi-step reductions `mvnCullDyadicPointsSteps`,
  `mvnCullDyadicPointsToThree`, and `mvnCullDyadicVelocitiesSteps`), proving endpoint preservation,
  reduction to `3` points, exact invariance of geodesic dyadic discretizations, and preservation
  of total Fisher–Rao distance.

## Main declarations

- `Papers.arxiv_2306_01278.mvnUniformGridParam`,
  `Papers.arxiv_2306_01278.mvnGeodesicUniformGrid`,
  `Papers.arxiv_2306_01278.mvnGeodesicUniformGrid_zero`,
  `Papers.arxiv_2306_01278.mvnGeodesicUniformGrid_last`
- `Papers.arxiv_2306_01278.mvnTwoStepSubcurve`,
  `Papers.arxiv_2306_01278.isMVNGeodesic_mvnTwoStepSubcurve`,
  `Papers.arxiv_2306_01278.mvnTwoStepSubcurve_half`,
  `Papers.arxiv_2306_01278.mvnUniformGrid_initial_velocity_recovery`,
  `Papers.arxiv_2306_01278.sum_mvnUniformGrid_segment_length_eq`
- `Papers.arxiv_2306_01278.mvnCullDyadicPoints`,
  `Papers.arxiv_2306_01278.mvnCullDyadicVelocities`,
  `Papers.arxiv_2306_01278.mvnCullDyadicPointsSteps`,
  `Papers.arxiv_2306_01278.mvnCullDyadicPointsToThree`,
  `Papers.arxiv_2306_01278.mvnCullDyadicPoints_mvnGeodesicDyadicPoints`,
  `Papers.arxiv_2306_01278.sum_mvnCullDyadic_length_eq`

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  - Path refinement `MVNpathRefinement` and adaptive path refinement
    `MVNadaptivePathRefinement`: Section 4.3 (lines 554–594) and Algorithms S2 & S3
    (`\label{suppalg:MVNmultishooting}`,
    lines 869–950; note that Algorithm S3 line 911 writes `2^{m+1}` for the `2^m + 1` dyadic
    grid size of Section 4.3 line 591 and line 933).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### Path refinement and adaptive dyadic point culling -/

section PathRefinementAndCulling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform grid parameter `(k : ℝ) / ((N : ℝ) - 1)` for an `N`-point path discretization. -/
def mvnUniformGridParam (N k : ℕ) : ℝ :=
  (k : ℝ) / ((N : ℝ) - 1)

/-- Defining formula for `mvnUniformGridParam`. -/
theorem mvnUniformGridParam_def (N k : ℕ) :
    mvnUniformGridParam N k = (k : ℝ) / ((N : ℝ) - 1) := by rfl

/-- Uniform `N`-point geodesic discretization `a_k = mvnGeodesicFrom μ₀ S₀ R (k / (N - 1)) x B`.
-/
def mvnGeodesicUniformGrid (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnGeodesicFrom μ₀ S₀ R (mvnUniformGridParam N k) x B

/-- Defining formula for `mvnGeodesicUniformGrid`. -/
theorem mvnGeodesicUniformGrid_def (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) :
    mvnGeodesicUniformGrid μ₀ S₀ R x B N k =
      mvnGeodesicFrom μ₀ S₀ R (mvnUniformGridParam N k) x B := by rfl

/-- Initial grid point `k = 0` (`N ≥ 2`) of `mvnGeodesicUniformGrid` has positive spacing
`0 < t_1` and equals `(μ₀, S₀)`. -/
theorem mvnGeodesicUniformGrid_zero (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    (B : Matrix ι ι ℝ) {N : ℕ} (hN : 2 ≤ N) :
    0 < mvnUniformGridParam N 1 ∧ mvnGeodesicUniformGrid μ₀ S₀ R x B N 0 = (μ₀, S₀) := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨by rw [mvnUniformGridParam_def, Nat.cast_one]; positivity, ?_⟩
  rw [mvnGeodesicUniformGrid_def, mvnUniformGridParam_def, Nat.cast_zero, zero_div]
  exact mvnGeodesicFrom_zero μ₀ hS₀ hR x B

/-- Final grid point `k = N - 1` (`N ≥ 2`) of `mvnGeodesicUniformGrid` equals the geodesic
endpoint `mvnGeodesicFrom μ₀ S₀ R 1 x B`. -/
theorem mvnGeodesicUniformGrid_last (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {N : ℕ} (hN : 2 ≤ N) :
    mvnGeodesicUniformGrid μ₀ S₀ R x B N (N - 1) = mvnGeodesicFrom μ₀ S₀ R 1 x B := by
  have hN_sub : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [mvnGeodesicUniformGrid_def, mvnUniformGridParam_def, hcast, div_self hN_sub]

/-- Positive definiteness of the covariance along `mvnGeodesicUniformGrid` (`N ≥ 2`, `k ≤ N - 1`,
with `0 < t_1` and `t_k ∈ [0, 1]`). -/
theorem posDef_mvnGeodesicUniformGrid_snd (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : k ≤ N - 1) :
    0 < mvnUniformGridParam N 1 ∧ mvnUniformGridParam N k ∈ Set.Icc (0 : ℝ) 1 ∧
      (mvnGeodesicUniformGrid μ₀ S₀ R x B N k).2.PosDef := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hmem : mvnUniformGridParam N k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [mvnUniformGridParam_def, Set.mem_Icc]
    refine ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr ?_⟩
    have hkR : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hkR
  exact ⟨by rw [mvnUniformGridParam_def, Nat.cast_one]; positivity, hmem,
    posDef_mvnGeodesicFrom_snd μ₀ hS₀ hR (mvnUniformGridParam N k) x hB⟩

/-- Instantaneous velocity `(dμ(t), dΣ(t))` of `mvnGeodesicFrom μ₀ S₀ R t x B` at time `t`. -/
def mvnGeodesicFromVel (S₀ R : Matrix ι ι ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnAffineTangent (mvnOriginMatrix S₀ R)
    ((mvnOriginGeodesic t x B).2.toEuclideanLin x,
      (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1))

/-- Defining formula for `mvnGeodesicFromVel`. -/
theorem mvnGeodesicFromVel_def (S₀ R : Matrix ι ι ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicFromVel S₀ R t x B =
      mvnAffineTangent (mvnOriginMatrix S₀ R)
        ((mvnOriginGeodesic t x B).2.toEuclideanLin x,
          (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1)) := by rfl

/-- At `t = 0`, `mvnGeodesicFromVel S₀ R 0 x B` equals the pushed-back initial velocity
`mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B)`. -/
@[simp, grind =]
theorem mvnGeodesicFromVel_zero (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnGeodesicFromVel S₀ R 0 x B = mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B) := by
  rw [mvnGeodesicFromVel_def, mvnOriginGeodesic_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, mvnOuter_zero_right, sub_zero, one_mul]

private lemma isMVNGeodesic_mvnGeodesicFromVel (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) :
    IsMVNGeodesic
      (fun t ↦ (mvnGeodesicFrom μ₀ S₀ R t x B).1)
      (fun t ↦ (mvnGeodesicFromVel S₀ R t x B).1)
      (fun t ↦ (mvnGeodesicFrom μ₀ S₀ R t x B).2)
      (fun t ↦ (mvnGeodesicFromVel S₀ R t x B).2) := by
  simpa only [← mvnGeodesicFromVel_def] using isMVNGeodesic_mvnGeodesicFrom μ₀ hS₀ hR hB x

/-- Two-step geodesic sub-curve `s ↦ γ((k + 2s) / (N - 1))` connecting grid point `k` (`s = 0`)
to grid point `k + 2` (`s = 1`). -/
def mvnTwoStepSubcurve (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) (s : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnGeodesicFrom μ₀ S₀ R (((k : ℝ) + 2 * s) / ((N : ℝ) - 1)) x B

/-- Defining formula for `mvnTwoStepSubcurve`. -/
theorem mvnTwoStepSubcurve_def (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) (s : ℝ) :
    mvnTwoStepSubcurve μ₀ S₀ R x B N k s =
      mvnGeodesicFrom μ₀ S₀ R (((k : ℝ) + 2 * s) / ((N : ℝ) - 1)) x B := by rfl

/-- Velocity curve along `mvnTwoStepSubcurve`. -/
def mvnTwoStepSubcurveVelocity (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) (s : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (2 / ((N : ℝ) - 1)) • mvnGeodesicFromVel S₀ R (((k : ℝ) + 2 * s) / ((N : ℝ) - 1)) x B

/-- Defining formula for `mvnTwoStepSubcurveVelocity`. -/
theorem mvnTwoStepSubcurveVelocity_def (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) (s : ℝ) :
    mvnTwoStepSubcurveVelocity S₀ R x B N k s =
      (2 / ((N : ℝ) - 1)) •
        mvnGeodesicFromVel S₀ R (((k : ℝ) + 2 * s) / ((N : ℝ) - 1)) x B := by rfl

/-- Every two-step sub-curve `mvnTwoStepSubcurve` (`N ≥ 2`) advances forward (`0 < 2 / (N - 1)`)
and satisfies the second-order MVN geodesic equations `IsMVNGeodesic`. -/
theorem isMVNGeodesic_mvnTwoStepSubcurve (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    0 < (2 : ℝ) / ((N : ℝ) - 1) ∧
      IsMVNGeodesic
        (fun s ↦ (mvnTwoStepSubcurve μ₀ S₀ R x B N k s).1)
        (fun s ↦ (mvnTwoStepSubcurveVelocity S₀ R x B N k s).1)
        (fun s ↦ (mvnTwoStepSubcurve μ₀ S₀ R x B N k s).2)
        (fun s ↦ (mvnTwoStepSubcurveVelocity S₀ R x B N k s).2) := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨by positivity, ?_⟩
  have haff := (isMVNGeodesic_mvnGeodesicFromVel μ₀ hS₀ hR hB x).comp_affine
    (2 / ((N : ℝ) - 1)) ((k : ℝ) / ((N : ℝ) - 1))
  have hparam : ∀ s : ℝ, (2 / ((N : ℝ) - 1)) * s + (k : ℝ) / ((N : ℝ) - 1) =
      ((k : ℝ) + 2 * s) / ((N : ℝ) - 1) := fun s ↦ by ring
  simpa only [mvnTwoStepSubcurve_def, mvnTwoStepSubcurveVelocity_def, hparam, Prod.smul_fst,
    Prod.smul_snd] using haff

/-- At `s = 0` (`N ≥ 2`), `mvnTwoStepSubcurve` starts at grid point `k` with `t_k < t_{k+1}`. -/
theorem mvnTwoStepSubcurve_zero (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    mvnUniformGridParam N k < mvnUniformGridParam N (k + 1) ∧
      mvnTwoStepSubcurve μ₀ S₀ R x B N k 0 = mvnGeodesicUniformGrid μ₀ S₀ R x B N k := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨?_, by simp [mvnTwoStepSubcurve_def, mvnGeodesicUniformGrid_def,
    mvnUniformGridParam_def]⟩
  rw [mvnUniformGridParam_def, mvnUniformGridParam_def, Nat.cast_add, Nat.cast_one]
  exact div_lt_div_of_pos_right (lt_add_one (k : ℝ)) hN_pos

/-- At `s = 1` (`N ≥ 2`), `mvnTwoStepSubcurve` reaches grid point `k + 2` with `t_k < t_{k+2}`.
-/
theorem mvnTwoStepSubcurve_one (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    mvnUniformGridParam N k < mvnUniformGridParam N (k + 2) ∧
      mvnTwoStepSubcurve μ₀ S₀ R x B N k 1 = mvnGeodesicUniformGrid μ₀ S₀ R x B N (k + 2) := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨?_, ?_⟩
  · rw [mvnUniformGridParam_def, mvnUniformGridParam_def, Nat.cast_add, Nat.cast_ofNat]
    exact div_lt_div_of_pos_right (by linarith) hN_pos
  · rw [mvnTwoStepSubcurve_def, mvnGeodesicUniformGrid_def, mvnUniformGridParam_def, Nat.cast_add,
      Nat.cast_ofNat]
    ring_nf

/-- Midpoint fixed-point property (`N ≥ 2`): at `s = 1 / 2`, the two-step geodesic connecting `a_k`
and `a_{k+2}` passes through the exact intermediate grid point `a_{k+1}` with
`t_k < t_{k+1} < t_{k+2}`. -/
theorem mvnTwoStepSubcurve_half (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (mvnUniformGridParam N k < mvnUniformGridParam N (k + 1) ∧
      mvnUniformGridParam N (k + 1) < mvnUniformGridParam N (k + 2)) ∧
      mvnTwoStepSubcurve μ₀ S₀ R x B N k (1 / 2) =
        mvnGeodesicUniformGrid μ₀ S₀ R x B N (k + 1) := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mvnUniformGridParam_def, mvnUniformGridParam_def, Nat.cast_add, Nat.cast_one]
    exact div_lt_div_of_pos_right (lt_add_one (k : ℝ)) hN_pos
  · rw [mvnUniformGridParam_def, mvnUniformGridParam_def, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    exact div_lt_div_of_pos_right (by linarith) hN_pos
  · rw [mvnTwoStepSubcurve_def, mvnGeodesicUniformGrid_def, mvnUniformGridParam_def, Nat.cast_add,
      Nat.cast_one]
    ring_nf

/-- Initial `s`-velocity `v_{k+1} = mvnTwoStepSubcurveVelocity ... k 0` of the `k`-th two-step
sub-curve. -/
def mvnTwoStepInitialVel (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnTwoStepSubcurveVelocity S₀ R x B N k 0

/-- Defining formula for `mvnTwoStepInitialVel`. -/
theorem mvnTwoStepInitialVel_def (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) :
    mvnTwoStepInitialVel S₀ R x B N k =
      (2 / ((N : ℝ) - 1)) • mvnGeodesicFromVel S₀ R (mvnUniformGridParam N k) x B := by
  simp [mvnTwoStepInitialVel, mvnTwoStepSubcurveVelocity_def, mvnUniformGridParam_def]

/-- Initial velocity recovery: scaling the first two-step geodesic velocity
`v₁ = mvnTwoStepInitialVel S₀ R x B N 0` by `(1 / 2) * (N - 1)` recovers the exact geodesic
initial velocity `mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B)` for every `N ≥ 2`. -/
theorem mvnUniformGrid_initial_velocity_recovery (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ((1 / 2 : ℝ) * ((N : ℝ) - 1)) • mvnTwoStepInitialVel S₀ R x B N 0 =
      mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B) := by
  have hN_sub : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hparam0 : mvnUniformGridParam N 0 = 0 := by simp [mvnUniformGridParam_def]
  rw [mvnTwoStepInitialVel_def, hparam0, mvnGeodesicFromVel_zero, smul_smul]
  have hcoeff : (1 / 2 : ℝ) * ((N : ℝ) - 1) * (2 / ((N : ℝ) - 1)) = 1 := by field_simp [hN_sub]
  rw [hcoeff, one_smul]

/-- Single-step segment initial velocity `(1 / (N - 1)) • dγ(k / (N - 1))` connecting `a_k` to
`a_{k+1}`. -/
def mvnOneStepInitialVel (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (1 / ((N : ℝ) - 1)) • mvnGeodesicFromVel S₀ R (mvnUniformGridParam N k) x B

/-- Defining formula for `mvnOneStepInitialVel`. -/
theorem mvnOneStepInitialVel_def (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (N k : ℕ) :
    mvnOneStepInitialVel S₀ R x B N k =
      (1 / ((N : ℝ) - 1)) • mvnGeodesicFromVel S₀ R (mvnUniformGridParam N k) x B := by rfl

/-- Exact halving relation `(1 / 2) • v_{two-step} = v_{one-step}` between the two-step
velocity and the single-step segment velocity (`N ≥ 2`, `1 / (N - 1) > 0`). -/
theorem mvnOneStepInitialVel_eq_half_mvnTwoStepInitialVel
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    0 < (1 : ℝ) / ((N : ℝ) - 1) ∧
      mvnOneStepInitialVel S₀ R x B N k = (1 / 2 : ℝ) • mvnTwoStepInitialVel S₀ R x B N k := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨by positivity, ?_⟩
  rw [mvnOneStepInitialVel_def, mvnTwoStepInitialVel_def, smul_smul]; congr 1; ring

/-- Constant single-step segment Fisher–Rao length `(1 / (N - 1)) * mvnOriginGeodesicDist x B` at
every grid point `k` (`N ≥ 2`). -/
theorem mvnUniformGrid_segment_fisherNorm_eq (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    mvnFisherNorm (mvnGeodesicUniformGrid μ₀ S₀ R x B N k).2
        (mvnOneStepInitialVel S₀ R x B N k) =
      (1 / ((N : ℝ) - 1)) * mvnOriginGeodesicDist x B := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hscale_nonneg : 0 ≤ (1 : ℝ) / ((N : ℝ) - 1) := div_nonneg zero_le_one hN_pos.le
  have hg := isMVNGeodesic_mvnGeodesicFromVel μ₀ hS₀ hR hB x
  rw [mvnOneStepInitialVel_def, mvnGeodesicUniformGrid_def, mvnFisherNorm_smul,
    abs_of_nonneg hscale_nonneg, ← Prod.mk.eta (p := mvnGeodesicFromVel S₀ R _ x B),
    hg.mvnFisherNorm_eq (mvnUniformGridParam N k), Prod.mk.eta,
    mvnGeodesicFrom_zero μ₀ hS₀ hR x B, mvnGeodesicFromVel_zero,
    mvnFisherNorm_mvnOriginMatrix hS₀ hR, ← mvnOriginGeodesicDist_eq_mvnFisherNorm]

/-- Half-velocity two-step Fisher–Rao length `‖(1 / 2) • v_k‖_{a_k}`. -/
theorem mvnUniformGrid_twoStep_half_fisherNorm_eq (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    mvnFisherNorm (mvnGeodesicUniformGrid μ₀ S₀ R x B N k).2
        ((1 / 2 : ℝ) • mvnTwoStepInitialVel S₀ R x B N k) =
      (1 / ((N : ℝ) - 1)) * mvnOriginGeodesicDist x B := by
  rw [← (mvnOneStepInitialVel_eq_half_mvnTwoStepInitialVel S₀ R x B hN k).2]
  exact mvnUniformGrid_segment_fisherNorm_eq μ₀ hS₀ hR x hB hN k

/-- Additive total Fisher–Rao distance: summing the `N - 1` single-step segment Fisher–Rao
lengths along `mvnGeodesicUniformGrid` equals `mvnOriginGeodesicDist x B`. -/
theorem sum_mvnUniformGrid_segment_length_eq (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {N : ℕ} (hN : 2 ≤ N) :
    (∑ k : Fin (N - 1),
        mvnFisherNorm (mvnGeodesicUniformGrid μ₀ S₀ R x B N k.1).2
          (mvnOneStepInitialVel S₀ R x B N k.1)) =
      mvnOriginGeodesicDist x B := by
  have hN_sub : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp_rw [mvnUniformGrid_segment_fisherNorm_eq μ₀ hS₀ hR x hB hN]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  field_simp [hN_sub]

private lemma two_pow_eq_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k => simp [pow_succ, mul_comm]

/-- Adaptive dyadic point culling: given a `(2 ^ m + 1)`-point path `a` with `1 ≤ m`, deletes all
odd-indexed (0-based) points to form a `(2 ^ (m - 1) + 1)`-point path `i ↦ a (2 * i)`. -/
def mvnCullDyadicPoints {α : Type*} {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m + 1) → α) :
    Fin (2 ^ (m - 1) + 1) → α :=
  fun i ↦ a ⟨2 * i.1, by have := two_pow_eq_two_mul hm; omega⟩

/-- Defining formula for `mvnCullDyadicPoints`. -/
theorem mvnCullDyadicPoints_def {α : Type*} {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPoints hm a =
      fun i ↦ a ⟨2 * i.1, by have := two_pow_eq_two_mul hm; omega⟩ := by rfl

/-- Pointwise evaluation of `mvnCullDyadicPoints`. -/
@[simp, grind =]
theorem mvnCullDyadicPoints_apply {α : Type*} {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m + 1) → α)
    (i : Fin (2 ^ (m - 1) + 1)) (h : 2 * i.1 < 2 ^ m + 1) :
    mvnCullDyadicPoints hm a i = a ⟨2 * i.1, h⟩ := by rw [mvnCullDyadicPoints_def]

/-- Adaptive dyadic velocity doubling: given `2 ^ m` segment velocities `v` with `1 ≤ m`, returns
the `2 ^ (m - 1)` doubled segment velocities `i ↦ (2 : ℝ) • v (2 * i)`. -/
def mvnCullDyadicVelocities {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (2 ^ m) → E) : Fin (2 ^ (m - 1)) → E :=
  fun i ↦ (2 : ℝ) • v ⟨2 * i.1, by have := two_pow_eq_two_mul hm; omega⟩

/-- Defining formula for `mvnCullDyadicVelocities`. -/
theorem mvnCullDyadicVelocities_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (hm : 1 ≤ m) (v : Fin (2 ^ m) → E) :
    mvnCullDyadicVelocities hm v =
      fun i ↦ (2 : ℝ) • v ⟨2 * i.1, by have := two_pow_eq_two_mul hm; omega⟩ := by rfl

/-- Pointwise evaluation of `mvnCullDyadicVelocities`. -/
@[simp, grind =]
theorem mvnCullDyadicVelocities_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (hm : 1 ≤ m) (v : Fin (2 ^ m) → E) (i : Fin (2 ^ (m - 1))) (h : 2 * i.1 < 2 ^ m) :
    mvnCullDyadicVelocities hm v i = (2 : ℝ) • v ⟨2 * i.1, h⟩ := by
  rw [mvnCullDyadicVelocities_def]

/-- Preservation of the initial endpoint under `mvnCullDyadicPoints`. -/
theorem mvnCullDyadicPoints_zero {α : Type*} {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPoints hm a ⟨0, Nat.succ_pos _⟩ = a ⟨0, Nat.succ_pos _⟩ := by
  rw [mvnCullDyadicPoints_apply hm a ⟨0, Nat.succ_pos _⟩ (Nat.succ_pos _)]; rfl

/-- Preservation of the terminal endpoint under `mvnCullDyadicPoints`. -/
theorem mvnCullDyadicPoints_last {α : Type*} {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPoints hm a ⟨2 ^ (m - 1), Nat.lt_succ_self _⟩ =
      a ⟨2 ^ m, Nat.lt_succ_self _⟩ := by
  rw [mvnCullDyadicPoints_apply hm a ⟨2 ^ (m - 1), Nat.lt_succ_self _⟩
    (by have := two_pow_eq_two_mul hm; omega)]
  congr 1; exact Fin.ext (two_pow_eq_two_mul hm).symm

/-- Doubling of the first segment velocity under `mvnCullDyadicVelocities`. -/
theorem mvnCullDyadicVelocities_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (hm : 1 ≤ m) (v : Fin (2 ^ m) → E) :
    mvnCullDyadicVelocities hm v ⟨0, Nat.two_pow_pos (m - 1)⟩ =
      (2 : ℝ) • v ⟨0, Nat.two_pow_pos m⟩ := by
  rw [mvnCullDyadicVelocities_apply hm v ⟨0, Nat.two_pow_pos (m - 1)⟩ (Nat.two_pow_pos m)]; rfl

/-- Inductive `k`-step dyadic point culling reducing a `(2 ^ m + 1)`-point path (`k ≤ m`) to a
`(2 ^ (m - k) + 1)`-point path. -/
def mvnCullDyadicPointsSteps {α : Type*} (m : ℕ) :
    (k : ℕ) → k ≤ m → (Fin (2 ^ m + 1) → α) → (Fin (2 ^ (m - k) + 1) → α)
  | 0, _, a => a
  | k + 1, hk, a =>
      mvnCullDyadicPoints (Nat.sub_pos_of_lt hk)
        (mvnCullDyadicPointsSteps m k (Nat.le_of_succ_le hk) a)

/-- Zero-step dyadic culling leaves the path unchanged. -/
@[simp, grind =]
theorem mvnCullDyadicPointsSteps_zero {α : Type*} (m : ℕ) (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPointsSteps m 0 (Nat.zero_le m) a = a := by simp [mvnCullDyadicPointsSteps]

/-- Successor step of `mvnCullDyadicPointsSteps`. -/
theorem mvnCullDyadicPointsSteps_succ {α : Type*} (m k : ℕ) (hk : k + 1 ≤ m)
    (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPointsSteps m (k + 1) hk a =
      mvnCullDyadicPoints (Nat.sub_pos_of_lt hk)
        (mvnCullDyadicPointsSteps m k (Nat.le_of_succ_le hk) a) := by
  simp [mvnCullDyadicPointsSteps]

/-- Preservation of the initial endpoint under `k`-step dyadic culling. -/
theorem mvnCullDyadicPointsSteps_zero_index {α : Type*} (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (a : Fin (2 ^ m + 1) → α),
      mvnCullDyadicPointsSteps m k hk a ⟨0, Nat.succ_pos _⟩ = a ⟨0, Nat.succ_pos _⟩
  | 0, _, _ => by simp
  | k + 1, hk, a => by
      rw [mvnCullDyadicPointsSteps_succ, mvnCullDyadicPoints_zero,
        mvnCullDyadicPointsSteps_zero_index m k (Nat.le_of_succ_le hk) a]

/-- Preservation of the terminal endpoint under `k`-step dyadic culling. -/
theorem mvnCullDyadicPointsSteps_last_index {α : Type*} (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (a : Fin (2 ^ m + 1) → α),
      mvnCullDyadicPointsSteps m k hk a ⟨2 ^ (m - k), Nat.lt_succ_self _⟩ =
        a ⟨2 ^ m, Nat.lt_succ_self _⟩
  | 0, _, _ => by simp
  | k + 1, hk, a => by
      rw [mvnCullDyadicPointsSteps_succ]
      exact (mvnCullDyadicPoints_last (m := m - k) (Nat.sub_pos_of_lt hk)
        (mvnCullDyadicPointsSteps m k (Nat.le_of_succ_le hk) a)).trans
        (mvnCullDyadicPointsSteps_last_index m k (Nat.le_of_succ_le hk) a)

/-- Full adaptive culling to the `3`-point base path: for `1 ≤ m`, `m - 1` culling steps reduce
a `(2 ^ m + 1)`-point path to `Fin 3 → α`. -/
def mvnCullDyadicPointsToThree {α : Type*} {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m + 1) → α) :
    Fin 3 → α :=
  fun i ↦ mvnCullDyadicPointsSteps m (m - 1) (Nat.sub_le m 1) a
    (Fin.cast (by rw [Nat.sub_sub_self hm]; norm_num) i)

/-- Defining formula for `mvnCullDyadicPointsToThree`. -/
theorem mvnCullDyadicPointsToThree_def {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPointsToThree hm a = fun i ↦
      mvnCullDyadicPointsSteps m (m - 1) (Nat.sub_le m 1) a
        (Fin.cast (by rw [Nat.sub_sub_self hm]; norm_num) i) := by rfl

/-- The initial entry (`0`) of `mvnCullDyadicPointsToThree` is `a 0`. -/
theorem mvnCullDyadicPointsToThree_zero {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPointsToThree hm a 0 = a ⟨0, Nat.succ_pos _⟩ := by
  rw [mvnCullDyadicPointsToThree_def]; dsimp only
  have h0 : ∀ h : 3 = 2 ^ (m - (m - 1)) + 1, Fin.cast h (0 : Fin 3) = ⟨0, Nat.succ_pos _⟩ :=
    fun _ ↦ Fin.ext rfl
  rw [h0]; exact mvnCullDyadicPointsSteps_zero_index m (m - 1) (Nat.sub_le m 1) a

/-- The final entry (`2`) of `mvnCullDyadicPointsToThree` is `a (2 ^ m)`. -/
theorem mvnCullDyadicPointsToThree_two {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (a : Fin (2 ^ m + 1) → α) :
    mvnCullDyadicPointsToThree hm a 2 = a ⟨2 ^ m, Nat.lt_succ_self _⟩ := by
  rw [mvnCullDyadicPointsToThree_def]; dsimp only
  have h2 : ∀ h : 3 = 2 ^ (m - (m - 1)) + 1,
      Fin.cast h (2 : Fin 3) = ⟨2 ^ (m - (m - 1)), Nat.lt_succ_self _⟩ := by
    intro _; ext; simp [Nat.sub_sub_self hm]
  rw [h2]; exact mvnCullDyadicPointsSteps_last_index m (m - 1) (Nat.sub_le m 1) a

/-- Inductive `k`-step dyadic velocity doubling reducing `2 ^ m` segment velocities (`k ≤ m`) to
`2 ^ (m - k)` segment velocities. -/
def mvnCullDyadicVelocitiesSteps {E : Type*} [AddCommMonoid E] [Module ℝ E] (m : ℕ) :
    (k : ℕ) → k ≤ m → (Fin (2 ^ m) → E) → (Fin (2 ^ (m - k)) → E)
  | 0, _, v => v
  | k + 1, hk, v =>
      mvnCullDyadicVelocities (Nat.sub_pos_of_lt hk)
        (mvnCullDyadicVelocitiesSteps m k (Nat.le_of_succ_le hk) v)

/-- Zero-step dyadic velocity culling leaves the velocities unchanged. -/
@[simp, grind =]
theorem mvnCullDyadicVelocitiesSteps_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (m : ℕ)
    (v : Fin (2 ^ m) → E) :
    mvnCullDyadicVelocitiesSteps m 0 (Nat.zero_le m) v = v := by
  simp [mvnCullDyadicVelocitiesSteps]

/-- Successor step of `mvnCullDyadicVelocitiesSteps`. -/
theorem mvnCullDyadicVelocitiesSteps_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m k : ℕ) (hk : k + 1 ≤ m) (v : Fin (2 ^ m) → E) :
    mvnCullDyadicVelocitiesSteps m (k + 1) hk v =
      mvnCullDyadicVelocities (Nat.sub_pos_of_lt hk)
        (mvnCullDyadicVelocitiesSteps m k (Nat.le_of_succ_le hk) v) := by
  simp [mvnCullDyadicVelocitiesSteps]

/-- Dyadic `(2 ^ m + 1)`-point discretization along `mvnGeodesicFrom μ₀ S₀ R · x B`. -/
def mvnGeodesicDyadicPoints (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (m : ℕ) :
    Fin (2 ^ m + 1) → EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  fun k ↦ mvnGeodesicUniformGrid μ₀ S₀ R x B (2 ^ m + 1) k.1

/-- Defining formula for `mvnGeodesicDyadicPoints`. -/
theorem mvnGeodesicDyadicPoints_def (μ₀ : EuclideanSpace ℝ ι) (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (m : ℕ) :
    mvnGeodesicDyadicPoints μ₀ S₀ R x B m =
      fun k ↦ mvnGeodesicUniformGrid μ₀ S₀ R x B (2 ^ m + 1) k.1 := by rfl

/-- Dyadic `2 ^ m` segment velocities along `mvnGeodesicFrom μ₀ S₀ R · x B`. -/
def mvnGeodesicDyadicVelocities (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (m : ℕ) :
    Fin (2 ^ m) → EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  fun k ↦ mvnOneStepInitialVel S₀ R x B (2 ^ m + 1) k.1

/-- Defining formula for `mvnGeodesicDyadicVelocities`. -/
theorem mvnGeodesicDyadicVelocities_def (S₀ R : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (m : ℕ) :
    mvnGeodesicDyadicVelocities S₀ R x B m =
      fun k ↦ mvnOneStepInitialVel S₀ R x B (2 ^ m + 1) k.1 := by rfl

/-- Exact invariance of `mvnGeodesicDyadicPoints` under `mvnCullDyadicPoints`: culling level `m`
produces level `m - 1`. -/
theorem mvnCullDyadicPoints_mvnGeodesicDyadicPoints (μ₀ : EuclideanSpace ℝ ι)
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {m : ℕ} (hm : 1 ≤ m) :
    mvnCullDyadicPoints hm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) =
      mvnGeodesicDyadicPoints μ₀ S₀ R x B (m - 1) := by
  have hpow : (2 ^ m : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by exact_mod_cast two_pow_eq_two_mul hm
  ext i : 1
  rw [mvnCullDyadicPoints_apply hm _ i (by have := two_pow_eq_two_mul hm; omega),
    mvnGeodesicDyadicPoints_def, mvnGeodesicDyadicPoints_def]
  dsimp only
  rw [mvnGeodesicUniformGrid_def, mvnGeodesicUniformGrid_def, mvnUniformGridParam_def,
    mvnUniformGridParam_def]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_sub_cancel_right,
    Nat.cast_mul, hpow]
  have hpow_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (2 * (i.1 : ℝ)) / (2 * (2 : ℝ) ^ (m - 1)) = (i.1 : ℝ) / (2 : ℝ) ^ (m - 1) by
    field_simp [hpow_ne]]

/-- Exact invariance of `mvnGeodesicDyadicVelocities` under `mvnCullDyadicVelocities`: culling
and doubling level `m` segment velocities produces level `m - 1` segment velocities. -/
theorem mvnCullDyadicVelocities_mvnGeodesicDyadicVelocities
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {m : ℕ} (hm : 1 ≤ m) :
    mvnCullDyadicVelocities hm (mvnGeodesicDyadicVelocities S₀ R x B m) =
      mvnGeodesicDyadicVelocities S₀ R x B (m - 1) := by
  have hpow : (2 ^ m : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by exact_mod_cast two_pow_eq_two_mul hm
  have hpow_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  ext i : 1
  rw [mvnCullDyadicVelocities_apply hm _ i (by have := two_pow_eq_two_mul hm; omega),
    mvnGeodesicDyadicVelocities_def, mvnGeodesicDyadicVelocities_def]
  dsimp only
  rw [mvnOneStepInitialVel_def, mvnOneStepInitialVel_def, mvnUniformGridParam_def,
    mvnUniformGridParam_def, smul_smul]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_sub_cancel_right,
    Nat.cast_mul, hpow]
  rw [show (2 : ℝ) * (1 / (2 * (2 : ℝ) ^ (m - 1))) = 1 / (2 : ℝ) ^ (m - 1) by
      field_simp [hpow_ne],
    show (2 * (i.1 : ℝ)) / (2 * (2 : ℝ) ^ (m - 1)) = (i.1 : ℝ) / (2 : ℝ) ^ (m - 1) by
      field_simp [hpow_ne]]

/-- Inductive invariance of `mvnGeodesicDyadicPoints` under `k`-step culling. -/
theorem mvnCullDyadicPointsSteps_mvnGeodesicDyadicPoints (μ₀ : EuclideanSpace ℝ ι)
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      mvnCullDyadicPointsSteps m k hk (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) =
        mvnGeodesicDyadicPoints μ₀ S₀ R x B (m - k)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [mvnCullDyadicPointsSteps_succ,
        mvnCullDyadicPointsSteps_mvnGeodesicDyadicPoints μ₀ S₀ R x B m k (Nat.le_of_succ_le hk),
        mvnCullDyadicPoints_mvnGeodesicDyadicPoints μ₀ S₀ R x B (Nat.sub_pos_of_lt hk)]
      rfl

/-- Inductive invariance of `mvnGeodesicDyadicVelocities` under `k`-step culling. -/
theorem mvnCullDyadicVelocitiesSteps_mvnGeodesicDyadicVelocities
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      mvnCullDyadicVelocitiesSteps m k hk (mvnGeodesicDyadicVelocities S₀ R x B m) =
        mvnGeodesicDyadicVelocities S₀ R x B (m - k)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [mvnCullDyadicVelocitiesSteps_succ,
        mvnCullDyadicVelocitiesSteps_mvnGeodesicDyadicVelocities S₀ R x B m k
          (Nat.le_of_succ_le hk),
        mvnCullDyadicVelocities_mvnGeodesicDyadicVelocities S₀ R x B (Nat.sub_pos_of_lt hk)]
      rfl

/-- Adaptive culling of a `(2 ^ m + 1)`-point geodesic discretization down to `3` points recovers
the exact start point `(μ₀, S₀)` (`0`), geodesic midpoint `t = 1 / 2` (`1`), and endpoint `t = 1`
(`2`). -/
theorem mvnCullDyadicPointsToThree_mvnGeodesicDyadicPoints (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) {m : ℕ} (hm : 1 ≤ m) :
    mvnCullDyadicPointsToThree hm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) 0 = (μ₀, S₀) ∧
      mvnCullDyadicPointsToThree hm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) 1 =
        mvnGeodesicFrom μ₀ S₀ R (1 / 2) x B ∧
      mvnCullDyadicPointsToThree hm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) 2 =
        mvnGeodesicFrom μ₀ S₀ R 1 x B := by
  have hsteps := mvnCullDyadicPointsSteps_mvnGeodesicDyadicPoints μ₀ S₀ R x B m (m - 1)
    (Nat.sub_le m 1)
  have hpoint : ∀ i : Fin 3,
      mvnCullDyadicPointsToThree hm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) i =
        mvnGeodesicFrom μ₀ S₀ R ((i.1 : ℝ) / 2) x B := fun i ↦ by
    rw [mvnCullDyadicPointsToThree_def, hsteps, mvnGeodesicDyadicPoints_def]
    dsimp only
    rw [mvnGeodesicUniformGrid_def, mvnUniformGridParam_def,
      show (((2 ^ (m - (m - 1)) + 1 : ℕ) : ℝ) - 1) = 2 by rw [Nat.sub_sub_self hm]; norm_num]
    rfl
  refine ⟨?_, by rw [hpoint 1]; norm_num, by rw [hpoint 2]; norm_num⟩
  rw [hpoint 0]; simp only [Fin.val_zero, Nat.cast_zero, zero_div]
  exact mvnGeodesicFrom_zero μ₀ hS₀ hR x B

/-- Total Fisher–Rao length of the `m`-level dyadic geodesic discretization equals
`mvnOriginGeodesicDist x B`. -/
theorem sum_mvnGeodesicDyadic_length_eq (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (m : ℕ) :
    (∑ k : Fin (2 ^ m),
        mvnFisherNorm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m k.castSucc).2
          (mvnGeodesicDyadicVelocities S₀ R x B m k)) =
      mvnOriginGeodesicDist x B := by
  have hN : 2 ≤ 2 ^ m + 1 := Nat.succ_le_succ (Nat.one_le_two_pow)
  have heq : (2 ^ m + 1) - 1 = 2 ^ m := Nat.add_sub_cancel _ 1
  have hsum := sum_mvnUniformGrid_segment_length_eq μ₀ hS₀ hR x hB hN
  rw [← (finCongr heq).sum_comp]
  simpa only [mvnGeodesicDyadicPoints_def, mvnGeodesicDyadicVelocities_def, Fin.val_castSucc,
    finCongr_apply_coe] using hsum

/-- Preservation of total Fisher–Rao length under adaptive dyadic culling along any geodesic:
the culled `(2 ^ (m - 1) + 1)`-point path with doubled segment velocities has the exact same
total Fisher–Rao distance `mvnOriginGeodesicDist x B`. -/
theorem sum_mvnCullDyadic_length_eq (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) {m : ℕ} (hm : 1 ≤ m) :
    (∑ k : Fin (2 ^ (m - 1)),
        mvnFisherNorm
          (mvnCullDyadicPoints hm (mvnGeodesicDyadicPoints μ₀ S₀ R x B m) k.castSucc).2
          (mvnCullDyadicVelocities hm (mvnGeodesicDyadicVelocities S₀ R x B m) k)) =
      mvnOriginGeodesicDist x B := by
  rw [mvnCullDyadicPoints_mvnGeodesicDyadicPoints μ₀ S₀ R x B hm,
    mvnCullDyadicVelocities_mvnGeodesicDyadicVelocities S₀ R x B hm]
  exact sum_mvnGeodesicDyadic_length_eq μ₀ hS₀ hR x hB (m - 1)

end PathRefinementAndCulling

end Papers.arxiv_2306_01278

end
