module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2301_04241.Pipeline

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Radial Rescaling Distortion and Per-Point Gaussian Bandwidth Schedules (§3.5–§3.8)

This module complements `ClosureReposition`, `ContinuationLoop`, `SpectralFeedback`, and `Pipeline`
for *A Continuation Method for Fitting a Bandlimited Curve to Points in the Plane*
(`arXiv:2301.04241v1`) in Lean with standard Lean axioms:

1. **Centroid Radial Rescaling Distortion (Remark `rem:repos1`, §3.5, lines 1322–1330)**:
   defines radial rescaling `radialScalePoint pBar c q = pBar + c • (q - pBar)` around the
   footpoint centroid `p̄`, verifies polar-radius scaling `|c| * r_i` and centroid invariance, and
   proves `radialScale_distorts_closest_point`: on `unitCircle` with fixed targets
   `C = ![(1, 0), (0, 2)]`, the initial footpoints `t̃ = ![0, 1/4]` globally minimize distance to
   `C`, whereas for every `c ≠ 0, 1` the radially rescaled curve fails the closest-point optimality
   condition at `t̃ 0 = 0` (`inner ℝ (tangentVec γ_c 0) (γ_c 0 - C 0) = π c (1 - c) ≠ 0`).
2. **Per-Point Gaussian Bandwidths `σ : Fin (n + 1) → ℝ` (§3.6, lines 1345, 1354–1355, 1379–1391)**:
   defines `openGaussianVarBasis`, `periodicGaussianVarBasis`, `openGaussianVarMatrix`, and
   `periodicGaussianVarMatrix` using individual bandwidths `σ_j` at each footpoint `t̃_j`, with
   exact uniform-bandwidth bridges back to `openGaussianMatrix` and `periodicGaussianMatrix`.
3. **Non-Uniform Collocation Singularity Counterexample (Erratum 6)**:
   `erratum_nonUniformOpenGaussian_singular_counterexample` constructs `n = 2`, `L = 1`, strictly
   increasing footpoints `t̃ = ![0, 1/2, 1] ⊆ [0, 1]`, and strictly positive per-point bandwidths
   `σ = ![4 log(4/3), 4 log(384/337), 4 log(4/3)]` whose open collocation matrix is singular
   (`G *ᵥ ![1, -3/2, 1] = 0`, `G.det = 0`, `¬ IsUnit G`) and admits no perturbation interpolating
   `C = ![(1, 0), (0, 0), (0, 0)]` from `p = 0`.
4. **Repaired `min_i σ_i` Strict Row Diagonal Dominance & Per-Point Continuation Pipelines (§3.6,
   line 1391, & §3.8)**:
   proves strict row diagonal dominance (`Matrix.IsStrictlyRowDiagDominant`), invertibility
   (`IsUnit`), and unique exact target-point collocation for both open and periodic per-point
   Gaussian matrices whenever `σMin ≤ σ j` exceeds the node-separation threshold controlled by
   `min_i σ_i`, instantiates both on a non-uniform schedule `σ = ![20, 30, 40]`, and lifts the
   open/closed continuation steps, iterates, spline pipelines, and ellipse benchmark to per-point
   bandwidth schedules `σ : Fin (n + 1) → ℝ`.

## Main declarations

* `radialScalePoint`, `polarRadius_radialScalePoint`, `pointCentroid_radialScalePoint`,
  `radialScale_distorts_closest_point`.
* `openGaussianVarBasis`, `periodicGaussianVarBasis`, `openGaussianVarMatrix`,
  `periodicGaussianVarMatrix`, `openGaussianVarMatrix_const`, `periodicGaussianVarMatrix_const`.
* `erratum_nonUniformOpenGaussian_singular_counterexample`.
* `isStrictlyRowDiagDominant_openGaussianVarMatrix`, `isUnit_openGaussianVarMatrix_of_min_sigma`,
  `existsUnique_openGaussianVar_perturbation`,
  `isStrictlyRowDiagDominant_periodicGaussianVarMatrix`,
  `isUnit_periodicGaussianVarMatrix_of_min_sigma`,
  `existsUnique_periodicGaussianVar_perturbation`, `nonUniform_gaussian_diagDominant_witness`.
* `openVarContinuationStep`, `openVarContinuationIterate`, `closedVarContinuationStep`,
  `closedVarContinuationIterate`, `openVarSpectralContinuationStep`,
  `closedVarSpectralContinuationStep`, `openVarSplinePipeline_spec`,
  `closedVarSplinePipeline_spec`, `ellipse_nonUniform_closed_benchmark`.

## Source correspondence

From `test131.tex` (`arXiv:2301.04241v1`):
* §3.5, Remark `rem:repos1` (lines 1322–1330): `radialScalePoint`,
  `polarRadius_radialScalePoint`, `pointCentroid_radialScalePoint`,
  `radialScale_distorts_closest_point`.
* §3.6 (lines 1345, 1354–1355, 1379–1391): `openGaussianVarBasis`, `periodicGaussianVarBasis`,
  `openGaussianVarMatrix`, `periodicGaussianVarMatrix`,
  `isStrictlyRowDiagDominant_openGaussianVarMatrix`,
  `isStrictlyRowDiagDominant_periodicGaussianVarMatrix`,
  `existsUnique_openGaussianVar_perturbation`, `existsUnique_periodicGaussianVar_perturbation`.
* §3.8 (lines 1523–1582): `openVarContinuationStep`, `closedVarContinuationStep`,
  `openVarSpectralContinuationStep`, `closedVarSpectralContinuationStep`,
  `openVarSplinePipeline_spec`, `closedVarSplinePipeline_spec`,
  `ellipse_nonUniform_closed_benchmark`.

## Formalization Notes

* `test131.tex` (`arXiv:2301.04241v1`), §3.6 (lines 1345,
  1379–1391), solves the `(n + 1) × (n + 1)` perturbation system with per-point bandwidths `σ_i`
  without requiring uniformity or a separation-dependent lower bound on `min_i σ_i`. Under
  strictly positive non-uniform `σ_i` on distinct footpoints in `[0, L]`, the collocation matrix
  can be singular (`erratum_nonUniformOpenGaussian_singular_counterexample`). Unique solvability
  is restored either by uniform bandwidth `σ_i ≡ σ₀ > 0` (`isUnit_openGaussianVarMatrix_const`,
  `isUnit_periodicGaussianVarMatrix_const`) or by a sufficiently large `min_i σ_i` giving strict
  row diagonal dominance (`isUnit_openGaussianVarMatrix_of_min_sigma`,
  `isUnit_periodicGaussianVarMatrix_of_min_sigma`).
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Real Matrix Topology

namespace Papers.arxiv_2301_04241

/-! ### Section 1: Centroid Radial Rescaling Distortion (Remark `rem:repos1`, §3.5) -/

section RadialRescaling

/-- Radial rescaling around center `pBar` by factor `c`: multiplies the polar distance `r_i` of
`q` from `pBar` by `c` (`rem:repos1`, §3.5, lines 1322–1330). -/
def radialScalePoint (pBar : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pBar + c • (q - pBar)

theorem radialScalePoint_def (pBar : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    radialScalePoint pBar c q = pBar + c • (q - pBar) := by rfl

@[simp, grind =]
theorem radialScalePoint_one (pBar q : EuclideanSpace ℝ (Fin 2)) :
    radialScalePoint pBar 1 q = q := by
  rw [radialScalePoint_def, one_smul, add_sub_cancel]

@[simp, grind =]
theorem radialScalePoint_zero (pBar q : EuclideanSpace ℝ (Fin 2)) :
    radialScalePoint pBar 0 q = pBar := by
  rw [radialScalePoint_def, zero_smul, add_zero]

theorem polarRadius_radialScalePoint (pBar : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    polarRadius pBar (radialScalePoint pBar c q) = |c| * polarRadius pBar q := by
  rw [polarRadius_def, polarRadius_def, radialScalePoint_def, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs]

theorem pointCentroid_radialScalePoint {m : ℕ} (c : ℝ)
    (p : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    pointCentroid (fun i ↦ radialScalePoint (pointCentroid p) c (p i)) = pointCentroid p := by
  rw [pointCentroid_def]
  have hsum : ∑ i : Fin (m + 1), radialScalePoint (pointCentroid p) c (p i) =
      ((m + 1 : ℝ)) • pointCentroid p := by
    simp_rw [radialScalePoint_def]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Finset.smul_sum,
      sum_sub_pointCentroid, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ (m + 1),
      Nat.cast_add, Nat.cast_one]
  rw [hsum, smul_smul, inv_mul_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0), one_smul]

theorem tangentVec_radialScalePoint {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (pBar : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    tangentVec (fun τ ↦ radialScalePoint pBar c (γ τ)) t = c • tangentVec γ t := by
  have hx0 : HasDerivAt (fun τ ↦ coordX (γ τ)) (coordX (deriv γ t)) t :=
    hasDerivAt_coordX hγ.hasDerivAt
  have hy0 : HasDerivAt (fun τ ↦ coordY (γ τ)) (coordY (deriv γ t)) t :=
    hasDerivAt_coordY hγ.hasDerivAt
  have hx := ((hx0.sub_const (coordX pBar)).const_mul c).const_add (coordX pBar)
  have hy := ((hy0.sub_const (coordY pBar)).const_mul c).const_add (coordY pBar)
  have hfun : (fun τ ↦ radialScalePoint pBar c (γ τ)) = fun τ ↦
      planarPoint (coordX pBar + c * (coordX (γ τ) - coordX pBar))
        (coordY pBar + c * (coordY (γ τ) - coordY pBar)) := by
    ext τ : 1; rw [radialScalePoint_def, planarPoint_ext_iff]; simp
  rw [tangentVec_def, tangentVec_def, hfun, (hasDerivAt_planarPoint hx hy).deriv,
    planarPoint_ext_iff]
  simp

/-- **Remark `rem:repos1` (§3.5, lines 1322–1330)**: rescaling a curve radially around its footpoint
centroid `p̄` by `c ≠ 1` while holding targets `C_i` fixed distorts the closest-point structure. On
`unitCircle` with `C = ![(1, 0), (0, 2)]`, the footpoints `t̃ = ![0, 1/4]` globally minimize
`t ↦ ‖unitCircle t - C i‖^2`, yet for every `c ≠ 0, 1` the radially scaled curve
`γ_c(t) = p̄ + c (unitCircle t - p̄)` satisfies
`⟨γ_c'(0), γ_c(0) - C 0⟩ = π c (1 - c) ≠ 0` and therefore `t̃ 0 = 0` is no longer even a local
closest point to `C 0`. -/
theorem radialScale_distorts_closest_point :
    let C : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarPoint 1 0, planarPoint 0 2]
    let t0 : Fin 2 → ℝ := ![0, 1 / 4]
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ unitCircle (t0 i)
    let pBar := pointCentroid p
    pBar = planarPoint (1 / 2) (1 / 2) ∧
      (∀ i : Fin 2, ∀ t : ℝ, ‖unitCircle (t0 i) - C i‖ ^ 2 ≤ ‖unitCircle t - C i‖ ^ 2) ∧
      ∀ c : ℝ, c ≠ 0 → c ≠ 1 →
        let γc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ radialScalePoint pBar c (unitCircle t)
        pointCentroid (fun i ↦ γc (t0 i)) = pBar ∧
          inner ℝ (tangentVec γc (t0 0)) (γc (t0 0) - C 0) = Real.pi * c * (1 - c) ∧
          ¬ IsLocalMin (fun t ↦ ‖γc t - C 0‖ ^ 2) (t0 0) := by
  intro C t0 p pBar
  have hp0 : p 0 = planarPoint 1 0 := by
    simp [p, t0, unitCircle_def]
  have hp1 : p 1 = planarPoint 0 1 := by
    change unitCircle (1 / 4) = planarPoint 0 1
    rw [unitCircle_def, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
  have hpBar : pBar = planarPoint (1 / 2) (1 / 2) := by
    rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid, Fin.sum_univ_two,
      Fin.sum_univ_two, hp0, hp1]
    simp; norm_num
  have hmin : ∀ i : Fin 2, ∀ t : ℝ, ‖unitCircle (t0 i) - C i‖ ^ 2 ≤ ‖unitCircle t - C i‖ ^ 2 := by
    intro i t
    fin_cases i
    · change ‖p 0 - planarPoint 1 0‖ ^ 2 ≤ ‖unitCircle t - planarPoint 1 0‖ ^ 2
      rw [hp0, sub_self, norm_zero, zero_pow (by norm_num)]; positivity
    · change ‖p 1 - planarPoint 0 2‖ ^ 2 ≤ ‖unitCircle t - planarPoint 0 2‖ ^ 2
      have h1 : ‖p 1 - planarPoint 0 2‖ ^ 2 = 1 := by
        rw [hp1, norm_sq_eq_coord]; simp; norm_num
      rw [h1, unitCircle_def, norm_sq_eq_coord]
      simp only [coordX_sub, coordY_sub, coordX_planarPoint, coordY_planarPoint, sub_zero]
      have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
      have hle : Real.sin (2 * Real.pi * t) ≤ 1 := Real.sin_le_one _
      nlinarith
  refine ⟨hpBar, hmin, fun c hc0 hc1 ↦ ?_⟩
  intro γc
  have hcent : pointCentroid (fun i ↦ γc (t0 i)) = pBar := pointCentroid_radialScalePoint c p
  have htan0 : tangentVec γc (t0 0) = planarPoint 0 (2 * Real.pi * c) := by
    have ht0 : t0 0 = 0 := rfl
    rw [ht0, tangentVec_radialScalePoint (contDiff_unitCircle.differentiable (by simp) 0) pBar c,
      tangentVec_unitCircle 0, unitCircleAngle_def, planarPoint_ext_iff]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hdiff0 : γc (t0 0) - C 0 = planarPoint ((c - 1) / 2) ((1 - c) / 2) := by
    have ht0 : t0 0 = 0 := rfl
    have hu0 : unitCircle 0 = planarPoint 1 0 := hp0
    have hC0 : C 0 = planarPoint 1 0 := rfl
    dsimp only [γc]
    rw [ht0, radialScalePoint_def, hpBar, hu0, hC0, planarPoint_ext_iff]
    simp; constructor <;> ring
  have hinner : inner ℝ (tangentVec γc (t0 0)) (γc (t0 0) - C 0) = Real.pi * c * (1 - c) := by
    rw [htan0, hdiff0, inner_planarPoint]; ring
  have hne : inner ℝ (tangentVec γc (t0 0)) (γc (t0 0) - C 0) ≠ 0 := by
    rw [hinner]
    exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc0) (sub_ne_zero.mpr hc1.symm)
  have hnotmin : ¬ IsLocalMin (fun t ↦ ‖γc t - C 0‖ ^ 2) (t0 0) := by
    intro hloc
    have hdiff : DifferentiableAt ℝ γc (t0 0) := by
      have hfun : γc = fun t ↦ pBar + c • (unitCircle t - pBar) :=
        funext fun t ↦ radialScalePoint_def pBar c (unitCircle t)
      rw [hfun]
      exact (differentiableAt_const pBar).add
        (((contDiff_unitCircle.differentiable (by simp) _).sub
          (differentiableAt_const pBar)).const_smul c)
    exact hne (tangential_orthogonality_of_closest_point hdiff hloc)
  exact ⟨hcent, hinner, hnotmin⟩

end RadialRescaling

/-! ### Section 2: Per-Point Gaussian Basis Families and Uniform Bridges (§3.6) -/

section PerPointGaussian

/-- Open-curve Gaussian perturbation basis with per-point bandwidths `σ : Fin (n + 1) → ℝ`
(`§3.6`, line 1345): `g_j(t) = exp (-σ_j ((t - t̃_j) / L)^2)`. -/
def openGaussianVarBasis {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ) :
    ℝ :=
  openGaussianBasis L (σ j) (t0 j) t

/-- Closed-curve $L$-periodized Gaussian perturbation basis with per-point bandwidths
`σ : Fin (n + 1) → ℝ` (`§3.6`, lines 1354–1355):
`g_j(t) = ∑' k : ℤ, exp (-σ_j ((t - t̃_j) / L + k)^2)`. -/
def periodicGaussianVarBasis {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ) :
    ℝ :=
  periodicGaussianBasis L (σ j) (t0 j) t

theorem openGaussianVarBasis_def {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (t : ℝ) :
    openGaussianVarBasis L σ t0 j t = openGaussianBasis L (σ j) (t0 j) t := by rfl

theorem periodicGaussianVarBasis_def {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (t : ℝ) :
    periodicGaussianVarBasis L σ t0 j t = periodicGaussianBasis L (σ j) (t0 j) t := by rfl

@[fun_prop] theorem contDiff_openGaussianVarBasis {n : ℕ} {m : ℕ∞ω} (L : ℝ)
    (σ t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ContDiff ℝ m (openGaussianVarBasis L σ t0 j) := by
  have heq : openGaussianVarBasis L σ t0 j = openGaussianBasis L (σ j) (t0 j) := by
    ext t; exact openGaussianVarBasis_def L σ t0 j t
  rw [heq]; exact contDiff_openGaussianBasis L (σ j) (t0 j)

@[fun_prop] theorem contDiff_periodicGaussianVarBasis {n : ℕ} {m : ℕ∞ω} {L : ℝ}
    {σ : Fin (n + 1) → ℝ} (hσ : ∀ j, 0 < σ j) (t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ContDiff ℝ m (periodicGaussianVarBasis L σ t0 j) := by
  have heq : periodicGaussianVarBasis L σ t0 j = periodicGaussianBasis L (σ j) (t0 j) := by
    ext t; exact periodicGaussianVarBasis_def L σ t0 j t
  rw [heq]; exact contDiff_periodicGaussianBasis (hσ j) (t0 j)

theorem periodicGaussianVarBasis_periodic {n : ℕ} {L : ℝ} (hL : L ≠ 0)
    (σ t0 : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Function.Periodic (periodicGaussianVarBasis L σ t0 j) L := by
  intro t
  rw [periodicGaussianVarBasis_def, periodicGaussianVarBasis_def]
  exact periodicGaussianBasis_periodic hL t

/-- Open-curve per-point Gaussian collocation matrix
`G_{i j} = openGaussianBasis L (σ j) (t0 j) (t0 i)` (`§3.6`, lines 1345, 1379–1391). -/
def openGaussianVarMatrix {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  gaussianCollocationMatrix (openGaussianVarBasis L σ t0) t0

/-- Closed-curve per-point periodic Gaussian collocation matrix
`G_{i j} = periodicGaussianBasis L (σ j) (t0 j) (t0 i)` (`§3.6`, lines 1354–1355, 1379–1391). -/
def periodicGaussianVarMatrix {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  gaussianCollocationMatrix (periodicGaussianVarBasis L σ t0) t0

theorem openGaussianVarMatrix_def {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) :
    openGaussianVarMatrix L σ t0 =
      gaussianCollocationMatrix (openGaussianVarBasis L σ t0) t0 := by rfl

theorem periodicGaussianVarMatrix_def {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ) :
    periodicGaussianVarMatrix L σ t0 =
      gaussianCollocationMatrix (periodicGaussianVarBasis L σ t0) t0 := by rfl

theorem openGaussianVarMatrix_apply {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) :
    openGaussianVarMatrix L σ t0 i j = openGaussianBasis L (σ j) (t0 j) (t0 i) := by
  rw [openGaussianVarMatrix_def, gaussianCollocationMatrix_apply, openGaussianVarBasis_def]

theorem periodicGaussianVarMatrix_apply {n : ℕ} (L : ℝ) (σ t0 : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) :
    periodicGaussianVarMatrix L σ t0 i j = periodicGaussianBasis L (σ j) (t0 j) (t0 i) := by
  rw [periodicGaussianVarMatrix_def, gaussianCollocationMatrix_apply, periodicGaussianVarBasis_def]

@[simp] theorem openGaussianVarMatrix_const {n : ℕ} (L σ₀ : ℝ) (t0 : Fin (n + 1) → ℝ) :
    openGaussianVarMatrix L (fun _ ↦ σ₀) t0 = openGaussianMatrix L σ₀ t0 := by
  ext i j; rw [openGaussianVarMatrix_apply, openGaussianMatrix_apply]

@[simp] theorem periodicGaussianVarMatrix_const {n : ℕ} (L σ₀ : ℝ) (t0 : Fin (n + 1) → ℝ) :
    periodicGaussianVarMatrix L (fun _ ↦ σ₀) t0 = periodicGaussianMatrix L σ₀ t0 := by
  ext i j; rw [periodicGaussianVarMatrix_apply, periodicGaussianMatrix_apply]

theorem isUnit_openGaussianVarMatrix_const {n : ℕ} {L σ₀ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ₀)
    {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0) :
    IsUnit (openGaussianVarMatrix L (fun _ ↦ σ₀) t0) := by
  rw [openGaussianVarMatrix_const]; exact isUnit_openGaussianMatrix hL hσ ht

theorem isUnit_periodicGaussianVarMatrix_const {n : ℕ} {L σ₀ : ℝ} (hσ : 0 < σ₀)
    {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ)) :
    IsUnit (periodicGaussianVarMatrix L (fun _ ↦ σ₀) t0) := by
  rw [periodicGaussianVarMatrix_const]; exact isUnit_periodicGaussianMatrix hσ ht_mod

end PerPointGaussian

/-! ### Section 3: Erratum 6 Counterexample — Singular Non-Uniform Collocation Matrix (§3.6) -/

section NonUniformCounterexample

/-- **Erratum 6 counterexample (§3.6, lines 1345, 1379–1391)**: under the paper's standing
assumptions (`L = 1 > 0`, strictly increasing footpoints `t̃ = ![0, 1/2, 1] ⊆ [0, 1]`, and strictly
positive per-point bandwidths `σ = ![4 log(4/3), 4 log(384/337), 4 log(4/3)]`), the non-uniform
open Gaussian collocation matrix `G_{ij} = exp(-σ_j (t̃_i - t̃_j)^2)` is singular:
`G *ᵥ ![1, -3/2, 1] = 0`, `G.det = 0`, `¬ IsUnit G`, and for `p = 0` and
`C = ![(1, 0), (0, 0), (0, 0)]` there exists no perturbation vector `(cx, cy)` satisfying
`perturbedPlanarCurve p (openGaussianVarBasis 1 σ t̃) cx cy (t̃ i) = C i` for all `i`. -/
theorem erratum_nonUniformOpenGaussian_singular_counterexample :
    let t0 : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let σ : Fin 3 → ℝ :=
      ![4 * Real.log (4 / 3), 4 * Real.log (384 / 337), 4 * Real.log (4 / 3)]
    let G := openGaussianVarMatrix 1 σ t0
    let C : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![planarPoint 1 0, planarPoint 0 0, planarPoint 0 0]
    (∀ i : Fin 3, 0 < σ i) ∧
      StrictMono t0 ∧
      (∀ i : Fin 3, t0 i ∈ Set.Icc (0 : ℝ) 1) ∧
      G *ᵥ ![1, -(3 / 2), 1] = 0 ∧
      G.det = 0 ∧
      ¬ IsUnit G ∧
      ¬ ∃ cx cy : Fin 3 → ℝ, ∀ i : Fin 3,
        perturbedPlanarCurve (fun _ ↦ 0) (openGaussianVarBasis 1 σ t0) cx cy (t0 i) = C i := by
  intro t0 σ G C
  have hσ_pos : ∀ i : Fin 3, 0 < σ i := fun i ↦ by
    fin_cases i <;>
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have ht_mono : StrictMono t0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢; norm_num
  have ht_mem : ∀ i : Fin 3, t0 i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [t0]; norm_num
  have hG_entry : ∀ i j : Fin 3,
      G i j = ![![(1 : ℝ), 337 / 384, 81 / 256], ![3 / 4, 1, 3 / 4],
        ![81 / 256, 337 / 384, 1]] i j := by
    have he1 : Real.exp (-(4 * Real.log (4 / 3)) * (1 / 4 : ℝ)) = 3 / 4 := by
      rw [show -(4 * Real.log (4 / 3)) * (1 / 4 : ℝ) = -Real.log (4 / 3) by ring, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
      norm_num
    have he2 : Real.exp (-(4 * Real.log (4 / 3))) = 81 / 256 := by
      rw [show -(4 * Real.log (4 / 3)) = ((4 : ℕ) : ℝ) * (-Real.log (4 / 3)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
      norm_num
    have he3 : Real.exp (-(4 * Real.log (384 / 337)) * (1 / 4 : ℝ)) = 337 / 384 := by
      rw [show -(4 * Real.log (384 / 337)) * (1 / 4 : ℝ) = -Real.log (384 / 337) by ring,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 384 / 337)]
      norm_num
    intro i j
    have hij : G i j = openGaussianBasis 1 (σ j) (t0 j) (t0 i) :=
      openGaussianVarMatrix_apply 1 σ t0 i j
    rw [hij, openGaussianBasis_def]
    fin_cases i <;> fin_cases j
    · change Real.exp (-(4 * Real.log (4 / 3)) * (((0 : ℝ) - 0) / 1) ^ 2) = 1; simp
    · change Real.exp (-(4 * Real.log (384 / 337)) * (((0 : ℝ) - 1 / 2) / 1) ^ 2) = 337 / 384
      convert he3 using 2; ring
    · change Real.exp (-(4 * Real.log (4 / 3)) * (((0 : ℝ) - 1) / 1) ^ 2) = 81 / 256
      convert he2 using 2; ring
    · change Real.exp (-(4 * Real.log (4 / 3)) * (((1 / 2 : ℝ) - 0) / 1) ^ 2) = 3 / 4
      convert he1 using 2; ring
    · change Real.exp (-(4 * Real.log (384 / 337)) * (((1 / 2 : ℝ) - 1 / 2) / 1) ^ 2) = 1; simp
    · change Real.exp (-(4 * Real.log (4 / 3)) * (((1 / 2 : ℝ) - 1) / 1) ^ 2) = 3 / 4
      convert he1 using 2; ring
    · change Real.exp (-(4 * Real.log (4 / 3)) * (((1 : ℝ) - 0) / 1) ^ 2) = 81 / 256
      convert he2 using 2; ring
    · change Real.exp (-(4 * Real.log (384 / 337)) * (((1 : ℝ) - 1 / 2) / 1) ^ 2) = 337 / 384
      convert he3 using 2; ring
    · change Real.exp (-(4 * Real.log (4 / 3)) * (((1 : ℝ) - 1) / 1) ^ 2) = 1; simp
  have hker : G *ᵥ ![1, -(3 / 2), 1] = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hG_entry]
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> norm_num
  have hleft : ![1, -(337 / 192), 1] ᵥ* G = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hG_entry]
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp <;> norm_num
  have hnot_unit : ¬ IsUnit G := by
    intro hu
    have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hu
    have hv0 : (![1, -(3 / 2), 1] : Fin 3 → ℝ) = 0 := by
      have h1 := congrArg (G⁻¹ *ᵥ ·) hker
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have h0 := congrFun hv0 0
    simp at h0
  have hdet0 : G.det = 0 := by
    by_contra hne
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hne))
  have hnosol : ¬ ∃ cx cy : Fin 3 → ℝ, ∀ i : Fin 3,
      perturbedPlanarCurve (fun _ ↦ 0) (openGaussianVarBasis 1 σ t0) cx cy (t0 i) = C i := by
    rintro ⟨cx, cy, h⟩
    have hx := ((perturbedPlanarCurve_eq_target_iff _ _ _ _ _ _).mp h).1
    have hdot : ![1, -(337 / 192), 1] ⬝ᵥ (G *ᵥ cx) = 0 := by
      rw [Matrix.dotProduct_mulVec, hleft, zero_dotProduct]
    have hdot_rhs : ![1, -(337 / 192), 1] ⬝ᵥ (fun i ↦ coordX (C i - 0)) = 1 := by
      simp [dotProduct, Fin.sum_univ_three, C]
    rw [← openGaussianVarMatrix_def] at hx
    rw [hx] at hdot
    linarith
  exact ⟨hσ_pos, ht_mono, ht_mem, hker, hdet0, hnot_unit, hnosol⟩

end NonUniformCounterexample

/-! ### Section 4: `min_i σ_i` Strict Row Diagonal Dominance & Periodic Decay (§3.6, line 1391) -/

section MinSigmaDiagDominance

/-- Open-curve strict row diagonal dominance controlled by `σMin ≤ σ j` (`§3.6`, line 1391):
if pairwise footpoints are separated by `|t̃_i - t̃_j| ≥ δ > 0`, `σ j ≥ σMin > 0`, and
`n * exp(-σMin * (δ / L)^2) < 1`, then `openGaussianVarMatrix L σ t0` is strictly row diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_openGaussianVarMatrix {n : ℕ} {L δ σMin : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (hsep : ∀ i j : Fin (n + 1), i ≠ j → δ ≤ |t0 i - t0 j|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * Real.exp (-σMin * (δ / L) ^ 2) < 1) :
    (openGaussianVarMatrix L σ t0).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [openGaussianVarMatrix_apply, openGaussianBasis_self, Real.norm_eq_abs, abs_one,
    Matrix.offDiagRowSum_def]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖openGaussianVarMatrix L σ t0 i j‖ ≤ Real.exp (-σMin * (δ / L) ^ 2) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [openGaussianVarMatrix_apply, Real.norm_eq_abs, abs_of_pos (openGaussianBasis_pos _ _ _ _)]
    have h1 := openGaussianBasis_decay hL (hσMin.le.trans (hσ j)) (hsep i j hij) hδ.le
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    nlinarith [hσ j, sq_nonneg (δ / L)]
  calc ∑ j ∈ Finset.univ.erase i, ‖openGaussianVarMatrix L σ t0 i j‖
      ≤ ∑ _j ∈ Finset.univ.erase i, Real.exp (-σMin * (δ / L) ^ 2) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (-σMin * (δ / L) ^ 2) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
    _ < 1 := hdom

theorem isUnit_openGaussianVarMatrix_of_min_sigma {n : ℕ} {L δ σMin : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (hsep : ∀ i j : Fin (n + 1), i ≠ j → δ ≤ |t0 i - t0 j|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * Real.exp (-σMin * (δ / L) ^ 2) < 1) :
    IsUnit (openGaussianVarMatrix L σ t0) :=
  (isStrictlyRowDiagDominant_openGaussianVarMatrix hL hδ hσMin hsep hσ hdom).isUnit

/-- Unique exact open-curve perturbation for per-point bandwidths `σ : Fin (n + 1) → ℝ` in the
`min_i σ_i` strict diagonal-dominance regime (`§3.6`, lines 1345, 1379–1391). -/
theorem existsUnique_openGaussianVar_perturbation {n : ℕ} {L δ σMin : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (hsep : ∀ i j : Fin (n + 1), i ≠ j → δ ≤ |t0 i - t0 j|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * Real.exp (-σMin * (δ / L) ^ 2) < 1)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ∃! c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      ∀ i : Fin (n + 1),
        perturbedPlanarCurve p (openGaussianVarBasis L σ t0) c.1 c.2 (t0 i) = C i :=
  existsUnique_perturbationCoeffs_of_isUnit p _ t0 C
    (by rw [← openGaussianVarMatrix_def]
        exact isUnit_openGaussianVarMatrix_of_min_sigma hL hδ hσMin hsep hσ hdom)

/-- Diagonal entries of the periodic Gaussian basis are at least `1` (from the `k = 0` term). -/
theorem one_le_periodicGaussianBasis_self {L σ t0 : ℝ} (hσ : 0 < σ) :
    1 ≤ periodicGaussianBasis L σ t0 t0 := by
  rw [periodicGaussianBasis_def]
  have hs := summable_periodicGaussianTerm hσ ((t0 - t0) / L)
  have h0 := hs.le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le
  simpa using h0

/-- Tail bound for the periodic Gaussian sum at fractional distance `δ ≤ |y| ≤ 1/2` from `ℤ`:
`∑' k : ℤ, exp(-σ (x + k)^2) ≤ exp(-σMin * δ^2) * (1 + 2 / (1 - exp(-σMin)))`. -/
theorem periodicGaussianBasis_le_of_torus_sep {L σ σMin δ t0 t : ℝ}
    (hσMin : 0 < σMin) (hσ : σMin ≤ σ) (hδ : 0 ≤ δ)
    (htorus : ∀ k : ℤ, δ ≤ |(t - t0) / L + (k : ℝ)|) :
    periodicGaussianBasis L σ t0 t ≤
      Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin))) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσMin hσ
  let x : ℝ := (t - t0) / L
  let m : ℤ := ⌊x + 1 / 2⌋
  let y : ℝ := x - (m : ℝ)
  have hm_le : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hm_gt : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have hy_lo : -(1 / 2 : ℝ) ≤ y := by dsimp [y]; linarith
  have hy_hi : y ≤ 1 / 2 := by dsimp [y]; linarith
  have hy_abs_le : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy_lo, hy_hi⟩
  have hy_abs_ge : δ ≤ |y| := by
    have h := htorus (-m)
    simpa [x, y, sub_eq_add_neg] using h
  have hδ_le : δ ≤ 1 / 2 := hy_abs_ge.trans hy_abs_le
  have hshift : periodicGaussianBasis L σ t0 t =
      ∑' k : ℤ, Real.exp (-σ * (y + (k : ℝ)) ^ 2) := by
    rw [periodicGaussianBasis_def, ← (Equiv.subRight m).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.subRight_apply, Int.cast_sub]; congr 2; dsimp [x, y]; ring
  rw [hshift]
  have hsum_y : Summable (fun k : ℤ ↦ Real.exp (-σ * (y + (k : ℝ)) ^ 2)) :=
    summable_periodicGaussianTerm hσ_pos y
  let maj : ℤ → ℝ := fun k ↦
    Real.exp (-σMin * δ ^ 2) *
      (Real.exp σMin * Real.exp (-(σMin * |(k : ℝ)|)) - if k = 0 then Real.exp σMin - 1 else 0)
  have hsum_abs : Summable (fun k : ℤ ↦ Real.exp σMin * Real.exp (-(σMin * |(k : ℝ)|))) :=
    (TauCeti.summable_exp_neg_mul_abs_int hσMin).mul_left (Real.exp σMin)
  have hsum_ite : Summable (fun k : ℤ ↦ if k = 0 then Real.exp σMin - 1 else 0) :=
    (hasSum_ite_eq (0 : ℤ) (Real.exp σMin - 1)).summable
  have hsum_maj : Summable maj := (hsum_abs.sub hsum_ite).mul_left (Real.exp (-σMin * δ ^ 2))
  have hle_k : ∀ k : ℤ, Real.exp (-σ * (y + (k : ℝ)) ^ 2) ≤ maj k := fun k ↦ by
    dsimp only [maj]
    by_cases hk0 : k = 0
    · subst hk0
      have hm0 : Real.exp (-σMin * δ ^ 2) *
          (Real.exp σMin * Real.exp (-(σMin * |((0 : ℤ) : ℝ)|)) -
            if (0 : ℤ) = 0 then Real.exp σMin - 1 else 0) = Real.exp (-σMin * δ ^ 2) := by
        simp
      rw [hm0, Int.cast_zero, add_zero]
      refine Real.exp_le_exp.mpr ?_
      have hysq : δ ^ 2 ≤ y ^ 2 := by
        calc δ ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ hδ hy_abs_ge 2
          _ = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg δ]
    · simp only [hk0, ↓reduceIte, sub_zero]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : δ ^ 2 + (|(k : ℝ)| - 1) ≤ (y + (k : ℝ)) ^ 2 := by
        rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          have habs : |(k : ℝ)| = -(k : ℝ) := abs_of_neg (by linarith)
          rw [habs]
          have h1 : -(k : ℝ) - 1 / 2 ≤ -(y + (k : ℝ)) := by linarith
          have h2 : (-(k : ℝ) - 1 / 2) ^ 2 ≤ (y + (k : ℝ)) ^ 2 := by
            rw [show (y + (k : ℝ)) ^ 2 = (-(y + (k : ℝ))) ^ 2 by ring]
            exact pow_le_pow_left₀ (by linarith) h1 2
          nlinarith [sq_nonneg (-(k : ℝ) - 1)]
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have habs : |(k : ℝ)| = (k : ℝ) := abs_of_pos (by linarith)
          rw [habs]
          have h1 : (k : ℝ) - 1 / 2 ≤ y + (k : ℝ) := by linarith
          have h2 : ((k : ℝ) - 1 / 2) ^ 2 ≤ (y + (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have hnn : 0 ≤ δ ^ 2 + (|(k : ℝ)| - 1) := by
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          exact_mod_cast this
        nlinarith [sq_nonneg δ]
      nlinarith
  have htsum_maj : ∑' k : ℤ, maj k =
      Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin))) := by
    dsimp only [maj]
    rw [tsum_mul_left, hsum_abs.tsum_sub hsum_ite, tsum_mul_left,
      TauCeti.tsum_int_exp_neg_mul_abs hσMin, tsum_ite_eq]
    congr 1
    have hden : 1 - Real.exp (-σMin) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -σMin < 0)]
    have hmul : Real.exp σMin * Real.exp (-σMin) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hden]
    linear_combination 2 * hmul
  calc ∑' k : ℤ, Real.exp (-σ * (y + (k : ℝ)) ^ 2)
      ≤ ∑' k : ℤ, maj k := hsum_y.tsum_le_tsum hle_k hsum_maj
    _ = Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin))) := htsum_maj

/-- Closed-curve strict row diagonal dominance controlled by `σMin ≤ σ j` (`§3.6`, line 1391):
if pairwise footpoints have torus separation `δ ≤ |(t̃_i - t̃_j) / L + k|` for all `k : ℤ`,
`σ j ≥ σMin > 0`, and `n * exp(-σMin * δ^2) * (1 + 2 / (1 - exp(-σMin))) < 1`, then
`periodicGaussianVarMatrix L σ t0` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_periodicGaussianVarMatrix {n : ℕ} {L δ σMin : ℝ}
    (hδ : 0 ≤ δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (htorus : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, δ ≤ |(t0 i - t0 j) / L + (k : ℝ)|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * (Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin)))) < 1) :
    (periodicGaussianVarMatrix L σ t0).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  rw [periodicGaussianVarMatrix_apply, Matrix.offDiagRowSum_def, Real.norm_eq_abs,
    abs_of_pos (periodicGaussianBasis_pos (lt_of_lt_of_le hσMin (hσ i)))]
  have hdiag : 1 ≤ periodicGaussianBasis L (σ i) (t0 i) (t0 i) :=
    one_le_periodicGaussianBasis_self (lt_of_lt_of_le hσMin (hσ i))
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖periodicGaussianVarMatrix L σ t0 i j‖ ≤
        Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin))) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [periodicGaussianVarMatrix_apply, Real.norm_eq_abs,
      abs_of_pos (periodicGaussianBasis_pos (lt_of_lt_of_le hσMin (hσ j)))]
    exact periodicGaussianBasis_le_of_torus_sep hσMin (hσ j) hδ (htorus i j hij)
  calc ∑ j ∈ Finset.univ.erase i, ‖periodicGaussianVarMatrix L σ t0 i j‖
      ≤ ∑ _j ∈ Finset.univ.erase i,
          (Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin)))) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * (Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin)))) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
    _ < 1 := hdom
    _ ≤ periodicGaussianBasis L (σ i) (t0 i) (t0 i) := hdiag

theorem isUnit_periodicGaussianVarMatrix_of_min_sigma {n : ℕ} {L δ σMin : ℝ}
    (hδ : 0 ≤ δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (htorus : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, δ ≤ |(t0 i - t0 j) / L + (k : ℝ)|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * (Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin)))) < 1) :
    IsUnit (periodicGaussianVarMatrix L σ t0) :=
  (isStrictlyRowDiagDominant_periodicGaussianVarMatrix hδ hσMin htorus hσ hdom).isUnit

/-- Unique exact closed-curve periodic perturbation for per-point bandwidths `σ : Fin (n + 1) → ℝ`
in the `min_i σ_i` strict diagonal-dominance regime (`§3.6`, lines 1354–1355, 1379–1391). -/
theorem existsUnique_periodicGaussianVar_perturbation {n : ℕ} {L δ σMin : ℝ}
    (hδ : 0 ≤ δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (htorus : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, δ ≤ |(t0 i - t0 j) / L + (k : ℝ)|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * (Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin)))) < 1)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ∃! c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      ∀ i : Fin (n + 1),
        perturbedPlanarCurve p (periodicGaussianVarBasis L σ t0) c.1 c.2 (t0 i) = C i :=
  existsUnique_perturbationCoeffs_of_isUnit p _ t0 C
    (by rw [← periodicGaussianVarMatrix_def]
        exact isUnit_periodicGaussianVarMatrix_of_min_sigma hδ hσMin htorus hσ hdom)

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x)⁻¹ := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) h1

private lemma exp_neg_le_inv_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
  have h1 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) h1

private lemma torus_sep_of_abs_bounds {d δ : ℝ} (hδ : 0 < δ) (hlo : δ ≤ |d|) (hhi : |d| ≤ 1 - δ)
    (k : ℤ) : δ ≤ |d + (k : ℝ)| := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hd : d ≤ 1 - δ := (le_abs_self d).trans hhi
    rw [abs_of_neg (by linarith)]; linarith
  · simpa using hlo
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hd : -(1 - δ) ≤ d := (abs_le.mp hhi).1
    rw [abs_of_pos (by linarith)]; linarith

/-- Concrete non-uniform per-point bandwidth witness (`n = 2`, `L = 1`, `t̃ = ![0, 1/3, 2/3]`,
`σ = ![20, 30, 40]`): proves `σ 0 ≠ σ 1`, strict row diagonal dominance, and invertibility for both
`openGaussianVarMatrix` and `periodicGaussianVarMatrix`. -/
theorem nonUniform_gaussian_diagDominant_witness :
    let t0 : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
    let σ : Fin 3 → ℝ := ![20, 30, 40]
    σ 0 ≠ σ 1 ∧
      (openGaussianVarMatrix 1 σ t0).IsStrictlyRowDiagDominant ∧
      IsUnit (openGaussianVarMatrix 1 σ t0) ∧
      (periodicGaussianVarMatrix 1 σ t0).IsStrictlyRowDiagDominant ∧
      IsUnit (periodicGaussianVarMatrix 1 σ t0) := by
  intro t0 σ
  have hσ_ne : σ 0 ≠ σ 1 := by simp [σ]
  have hσ_min : ∀ j : Fin 3, (20 : ℝ) ≤ σ j := fun j ↦ by
    fin_cases j <;> simp [σ] <;> norm_num
  have hsep : ∀ i j : Fin 3, i ≠ j → (1 / 3 : ℝ) ≤ |t0 i - t0 j| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢ <;> norm_num
  have hhi : ∀ i j : Fin 3, i ≠ j → |t0 i - t0 j| ≤ 1 - (1 / 3 : ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢ <;> norm_num
  have htorus : ∀ i j : Fin 3, i ≠ j → ∀ k : ℤ, (1 / 3 : ℝ) ≤ |(t0 i - t0 j) / 1 + (k : ℝ)| := by
    intro i j hij k; rw [div_one]
    exact torus_sep_of_abs_bounds (by norm_num) (hsep i j hij) (hhi i j hij) k
  have hexp_open : Real.exp (-(20 : ℝ) * (1 / 3 / 1) ^ 2) ≤ 3 / 20 := by
    have h1 := exp_neg_le_inv_poly4 (x := 20 * (1 / 3 / 1) ^ 2) (by norm_num)
    have h2 : -(20 : ℝ) * (1 / 3 / 1) ^ 2 = -(20 * (1 / 3 / 1) ^ 2) := by ring
    rw [h2]; exact h1.trans (by norm_num)
  have hexp_per : Real.exp (-(20 : ℝ) * (1 / 3) ^ 2) ≤ 3 / 20 := by
    simpa [div_one] using hexp_open
  have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 21 :=
    (exp_neg_le_inv_one_add (x := 20) (by norm_num)).trans (by norm_num)
  have hdom_open : (2 : ℝ) * Real.exp (-(20 : ℝ) * (1 / 3 / 1) ^ 2) < 1 := by linarith
  have hdom_per : (2 : ℝ) * (Real.exp (-(20 : ℝ) * (1 / 3) ^ 2) *
      (1 + 2 / (1 - Real.exp (-20 : ℝ)))) < 1 := by
    have hden_pos : 0 < 1 - Real.exp (-20 : ℝ) := by linarith
    have hfrac_nonneg : 0 ≤ 1 + 2 / (1 - Real.exp (-20 : ℝ)) := by
      have : 0 ≤ 2 / (1 - Real.exp (-20 : ℝ)) := div_nonneg (by norm_num) hden_pos.le
      linarith
    have hfrac : 2 / (1 - Real.exp (-20 : ℝ)) ≤ 21 / 10 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have hprod : Real.exp (-(20 : ℝ) * (1 / 3) ^ 2) * (1 + 2 / (1 - Real.exp (-20 : ℝ))) ≤
        (3 / 20) * (1 + 21 / 10) :=
      mul_le_mul hexp_per (by linarith) hfrac_nonneg (by norm_num)
    linarith
  have hdd_open := isStrictlyRowDiagDominant_openGaussianVarMatrix zero_lt_one (by norm_num)
    (by norm_num) hsep hσ_min hdom_open
  have hdd_per := isStrictlyRowDiagDominant_periodicGaussianVarMatrix (by norm_num) (by norm_num)
    htorus hσ_min hdom_per
  exact ⟨hσ_ne, hdd_open, hdd_open.isUnit, hdd_per, hdd_per.isUnit⟩

end MinSigmaDiagDominance

/-! ### Section 5: Per-Point Bandwidth Continuation Steps, Pipelines, & Ellipse Benchmark (§3.8) -/

section PerPointContinuation

/-- Open-curve continuation step with per-point Gaussian bandwidths `σ : Fin (n + 1) → ℝ`. -/
def openVarContinuationStep {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    ContinuationState :=
  let θIn := curveOpenAngleLift st.curve L
  let θ₁ := filteredOpenFunction L a
    (discreteChebyshevCoeff hN (fun j : Fin N ↦ θIn (cglNodeInterval L N j)))
  let s₁ := filteredOpenFunction L a
    (discreteChebyshevCoeff hN (fun j : Fin N ↦ curveSpeed st.curve (cglNodeInterval L N j)))
  let γNext := gaussianRepositionStep (openGaussianVarBasis L σ t0) t0 C
    (reconstructCurve (C 0) 0 s₁ θ₁)
  { theta := curveOpenAngleLift γNext L, speed := curveSpeed γNext, curve := γNext }

/-- `k`-fold iteration of `openVarContinuationStep`. -/
def openVarContinuationIterate {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → ContinuationState → ContinuationState
  | 0, st => st
  | k + 1, st =>
      openVarContinuationStep L σ (aSched k) N hN t0 C
        (openVarContinuationIterate L σ aSched N hN t0 C k st)

@[simp] theorem openVarContinuationIterate_zero {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    openVarContinuationIterate L σ aSched N hN t0 C 0 st = st := by rfl

theorem openVarContinuationIterate_succ {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (aSched : ℕ → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (st : ContinuationState) :
    openVarContinuationIterate L σ aSched N hN t0 C (k + 1) st =
      openVarContinuationStep L σ (aSched k) N hN t0 C
        (openVarContinuationIterate L σ aSched N hN t0 C k st) := by rfl

theorem openVarContinuationStep_const_eq {n : ℕ} (L σ₀ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    openVarContinuationStep L (fun _ ↦ σ₀) a N hN t0 C st =
      openContinuationStep L σ₀ a N hN t0 C st := by
  rw [openContinuationStep_def]; rfl

/-- Closed-curve continuation step with per-point Gaussian bandwidths `σ : Fin (n + 1) → ℝ`. -/
def closedVarContinuationStep {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (a : ℝ) (N : ℕ)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    ContinuationState :=
  let θIn := curveClosedAngleLift st.curve L
  let c : ℝ := 2 * Real.pi * (windingJump (θIn L - θIn 0) : ℝ)
  let θ₁ := filteredClosedAngle L c a (fun j : Fin N ↦ θIn (fourierNode L N j))
  let s₁ := filteredClosedSpeed L a (fun j : Fin N ↦ curveSpeed st.curve (fourierNode L N j))
  let γNext := gaussianRepositionStep (periodicGaussianVarBasis L σ t0) t0 C
    (reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁)
  { theta := curveClosedAngleLift γNext L, speed := curveSpeed γNext, curve := γNext }

/-- `k`-fold iteration of `closedVarContinuationStep`. -/
def closedVarContinuationIterate {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → ContinuationState → ContinuationState
  | 0, st => st
  | k + 1, st =>
      closedVarContinuationStep L σ (aSched k) N t0 C
        (closedVarContinuationIterate L σ aSched N t0 C k st)

@[simp] theorem closedVarContinuationIterate_zero {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ)
    (aSched : ℕ → ℝ) (N : ℕ) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (st : ContinuationState) :
    closedVarContinuationIterate L σ aSched N t0 C 0 st = st := by rfl

theorem closedVarContinuationIterate_succ {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (aSched : ℕ → ℝ)
    (N : ℕ) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (st : ContinuationState) :
    closedVarContinuationIterate L σ aSched N t0 C (k + 1) st =
      closedVarContinuationStep L σ (aSched k) N t0 C
        (closedVarContinuationIterate L σ aSched N t0 C k st) := by rfl

theorem closedVarContinuationStep_const_eq {n : ℕ} (L σ₀ a : ℝ) (N : ℕ)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    closedVarContinuationStep L (fun _ ↦ σ₀) a N t0 C st =
      closedContinuationStep L σ₀ a N t0 C st := by
  rw [closedContinuationStep_def]; rfl

/-- Open-curve spectral-feedback continuation step with per-point bandwidths
`σ : Fin (n + 1) → ℝ`. -/
def openVarSpectralContinuationStep {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (a : ℝ) (N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  let rep := openSpectralTangent L hN γ
  let γRaw := filteredOpenCurve (C 0) L a rep.2 rep.1
  gaussianRepositionStep (openGaussianVarBasis L σ t0) t0 C γRaw

/-- Closed-curve spectral-feedback continuation step with per-point bandwidths
`σ : Fin (n + 1) → ℝ`. -/
def closedVarSpectralContinuationStep {n : ℕ} (L : ℝ) (σ : Fin (n + 1) → ℝ) (a : ℝ) (N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  let c := closedSpectralJump L N hN γ
  let θ₁ := filteredClosedAngle L c a (closedSpectralAngleSamples L N hN γ)
  let s₁ := filteredClosedSpeed L a (closedSpectralSpeedSamples L N γ)
  let γRaw := reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁
  gaussianRepositionStep (periodicGaussianVarBasis L σ t0) t0 C γRaw

theorem openVarSpectralContinuationStep_const_eq {n : ℕ} (L σ₀ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    openVarSpectralContinuationStep L (fun _ ↦ σ₀) a N hN t0 C γ =
      openSpectralContinuationStep L σ₀ a N hN t0 C γ := by
  rw [openSpectralContinuationStep_def]; rfl

theorem closedVarSpectralContinuationStep_const_eq {n : ℕ} (L σ₀ a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    closedVarSpectralContinuationStep L (fun _ ↦ σ₀) a N hN t0 C γ =
      closedSpectralContinuationStep L σ₀ a N hN t0 C γ := by
  rw [closedSpectralContinuationStep_def]; rfl

/-- Single-step invariants for `openVarContinuationStep` under any invertible per-point collocation
matrix `IsUnit (openGaussianVarMatrix L σ t0)`. -/
theorem openVarContinuationStep_spec_of_isUnit {n : ℕ} {L : ℝ} {σ : Fin (n + 1) → ℝ}
    (a : ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (hG : IsUnit (openGaussianVarMatrix L σ t0))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    let st' := openVarContinuationStep L σ a N hN t0 C st
    ContDiff ℝ ∞ st'.curve ∧
      st'.speed = curveSpeed st'.curve ∧
      st'.theta = curveOpenAngleLift st'.curve L ∧
      (∀ i : Fin (n + 1), st'.curve (t0 i) = C i) := by
  dsimp only [openVarContinuationStep]
  have hγRaw_cd : ContDiff ℝ ∞
      (reconstructCurve (C 0) 0
        (filteredOpenFunction L a
          (discreteChebyshevCoeff hN (fun j : Fin N ↦ curveSpeed st.curve (cglNodeInterval L N j))))
        (filteredOpenFunction L a
          (discreteChebyshevCoeff hN
            (fun j : Fin N ↦ curveOpenAngleLift st.curve L (cglNodeInterval L N j))))) :=
    contDiff_reconstructCurve_infty (contDiff_filteredOpenFunction L a _ ∞)
      (contDiff_filteredOpenFunction L a _ ∞)
  refine ⟨contDiff_gaussianRepositionStep hγRaw_cd (contDiff_openGaussianVarBasis L σ t0),
    rfl, rfl, fun i ↦ gaussianRepositionStep_interpolates C _ ?_ i⟩
  rw [← openGaussianVarMatrix_def]; exact hG

/-- Single-step invariants for `closedVarContinuationStep` under any positive per-point bandwidths
with invertible collocation matrix `IsUnit (periodicGaussianVarMatrix L σ t0)`. -/
theorem closedVarContinuationStep_spec_of_isUnit {n : ℕ} {L : ℝ} (hL : 0 < L)
    {σ : Fin (n + 1) → ℝ} (hσ : ∀ j, 0 < σ j) (a : ℝ) (N : ℕ) {t0 : Fin (n + 1) → ℝ}
    (hG : IsUnit (periodicGaussianVarMatrix L σ t0))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    let st' := closedVarContinuationStep L σ a N t0 C st
    ContDiff ℝ ∞ st'.curve ∧
      Function.Periodic st'.curve L ∧
      st'.curve 0 = st'.curve L ∧
      st'.speed = curveSpeed st'.curve ∧
      Function.Periodic st'.speed L ∧
      st'.theta = curveClosedAngleLift st'.curve L ∧
      (∀ i : Fin (n + 1), st'.curve (t0 i) = C i) := by
  dsimp only [closedVarContinuationStep]
  set θIn := curveClosedAngleLift st.curve L
  set w₀ : ℤ := windingJump (θIn L - θIn 0)
  set c : ℝ := 2 * Real.pi * (w₀ : ℝ)
  set θ₁ := filteredClosedAngle L c a (fun j : Fin N ↦ θIn (fourierNode L N j))
  set s₁ := filteredClosedSpeed L a (fun j : Fin N ↦ curveSpeed st.curve (fourierNode L N j))
  set γRaw := reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁
  set γNext := gaussianRepositionStep (periodicGaussianVarBasis L σ t0) t0 C γRaw
  have hθ₁_cd : ContDiff ℝ ∞ θ₁ := contDiff_filteredClosedAngle L c a _ ∞
  have hs₁_cd : ContDiff ℝ ∞ s₁ := contDiff_filteredClosedSpeed L a _ ∞
  have hθ₁_per : Function.Periodic (fun t ↦ unitVec (θ₁ t)) L := fun t ↦ by
    dsimp only [θ₁]
    rw [(isQuasiPeriodic_def _ _ _).mp (quasiPeriodic_filteredClosedAngle hL.ne' c a _) t]
    exact unitVec_add_int_mul_two_pi (θ₁ t) w₀
  have hγRaw_cd : ContDiff ℝ ∞ γRaw :=
    contDiff_reconstructCurve_closeContinuousSpeed_infty (C 0) L hθ₁_cd hs₁_cd
  have hγRaw_per : Function.Periodic γRaw L :=
    periodic_reconstructCurve_closeContinuousSpeed hL hθ₁_cd.continuous hs₁_cd.continuous
      (periodic_filteredClosedSpeed hL.ne' a _) hθ₁_per
  have hγNext_cd : ContDiff ℝ ∞ γNext :=
    contDiff_gaussianRepositionStep hγRaw_cd (contDiff_periodicGaussianVarBasis hσ t0)
  have hγNext_per : Function.Periodic γNext L :=
    periodic_gaussianRepositionStep hγRaw_per (periodicGaussianVarBasis_periodic hL.ne' σ t0)
  refine ⟨hγNext_cd, hγNext_per, by simpa [zero_add] using (hγNext_per 0).symm, rfl,
    curveSpeed_periodic_of_periodic (hγNext_cd.differentiable (by simp)) hγNext_per, rfl,
    fun i ↦ gaussianRepositionStep_interpolates C γRaw ?_ i⟩
  rw [← periodicGaussianVarMatrix_def]; exact hG

theorem openVarSpectralContinuationStep_spec_of_isUnit {n : ℕ} {L : ℝ} {σ : Fin (n + 1) → ℝ}
    (a : ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ}
    (hG : IsUnit (openGaussianVarMatrix L σ t0))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    let γNext := openVarSpectralContinuationStep L σ a N hN t0 C γ
    ContDiff ℝ ∞ γNext ∧ ∀ i : Fin (n + 1), γNext (t0 i) = C i := by
  dsimp only [openVarSpectralContinuationStep]
  refine ⟨contDiff_gaussianRepositionStep (contDiff_filteredOpenCurve (C 0) L a _ _)
      (contDiff_openGaussianVarBasis L σ t0),
    fun i ↦ gaussianRepositionStep_interpolates C _ ?_ i⟩
  rw [← openGaussianVarMatrix_def]; exact hG

theorem closedVarSpectralContinuationStep_spec_of_isUnit {n : ℕ} {L : ℝ} (hL : 0 < L)
    {σ : Fin (n + 1) → ℝ} (hσ : ∀ j, 0 < σ j) (a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    {t0 : Fin (n + 1) → ℝ} (hG : IsUnit (periodicGaussianVarMatrix L σ t0))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    let γNext := closedVarSpectralContinuationStep L σ a N hN t0 C γ
    ContDiff ℝ ∞ γNext ∧ Function.Periodic γNext L ∧ γNext 0 = γNext L ∧
      ∀ i : Fin (n + 1), γNext (t0 i) = C i := by
  dsimp only [closedVarSpectralContinuationStep]
  set c := closedSpectralJump L N hN γ
  set θ₁ := filteredClosedAngle L c a (closedSpectralAngleSamples L N hN γ)
  set s₁ := filteredClosedSpeed L a (closedSpectralSpeedSamples L N γ)
  set γRaw := reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁
  set γNext := gaussianRepositionStep (periodicGaussianVarBasis L σ t0) t0 C γRaw
  have hθ₁_cd : ContDiff ℝ ∞ θ₁ := contDiff_filteredClosedAngle L c a _ ∞
  have hs₁_cd : ContDiff ℝ ∞ s₁ := contDiff_filteredClosedSpeed L a _ ∞
  obtain ⟨w, hw⟩ := exists_int_closedSpectralJump_eq_two_pi_mul L N hN γ
  have hc_eq : c = 2 * Real.pi * (w : ℝ) := hw
  have hθ₁_per : Function.Periodic (fun t ↦ unitVec (θ₁ t)) L := fun t ↦ by
    dsimp only [θ₁]
    rw [(isQuasiPeriodic_def _ _ _).mp (quasiPeriodic_filteredClosedAngle hL.ne' c a _) t]
    simpa only [hc_eq] using unitVec_add_int_mul_two_pi
      (filteredClosedAngle L c a (closedSpectralAngleSamples L N hN γ) t) w
  have hγRaw_cd : ContDiff ℝ ∞ γRaw :=
    contDiff_reconstructCurve_closeContinuousSpeed_infty (C 0) L hθ₁_cd hs₁_cd
  have hγRaw_per : Function.Periodic γRaw L :=
    periodic_reconstructCurve_closeContinuousSpeed hL hθ₁_cd.continuous hs₁_cd.continuous
      (periodic_filteredClosedSpeed hL.ne' a _) hθ₁_per
  have hγNext_cd : ContDiff ℝ ∞ γNext :=
    contDiff_gaussianRepositionStep hγRaw_cd (contDiff_periodicGaussianVarBasis hσ t0)
  have hγNext_per : Function.Periodic γNext L :=
    periodic_gaussianRepositionStep hγRaw_per (periodicGaussianVarBasis_periodic hL.ne' σ t0)
  refine ⟨hγNext_cd, hγNext_per, by simpa [zero_add] using (hγNext_per 0).symm,
    fun i ↦ gaussianRepositionStep_interpolates C γRaw ?_ i⟩
  rw [← periodicGaussianVarMatrix_def]; exact hG

/-- Open-curve Bézier-initialized pipeline with per-point bandwidths `σ : Fin (n + 1) → ℝ` under
the `min_i σ_i` strict diagonal-dominance condition (`§3.1`–`§3.8`). -/
theorem openVarSplinePipeline_spec {n : ℕ} (hn : 1 ≤ n) {δ σMin : ℝ}
    (hδ : 0 < δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (hsep : ∀ i j : Fin (n + 1), i ≠ j → δ ≤ |t0 i - t0 j|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * Real.exp (-σMin * (δ / (n : ℝ)) ^ 2) < 1)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (cLeft cRight : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    let st₀ := initialOpenSplineState n hn C cLeft cRight
    let stk := openVarContinuationIterate (n : ℝ) σ aSched N hN t0 C k st₀
    (k = 0 →
      ContDiffOn ℝ 2 stk.curve (Set.Icc 0 (n : ℝ)) ∧
        (∀ i : Fin (n + 1), stk.curve (i.val : ℝ) = C i)) ∧
      (1 ≤ k →
        ContDiff ℝ ∞ stk.curve ∧
          stk.speed = curveSpeed stk.curve ∧
          stk.theta = curveOpenAngleLift stk.curve (n : ℝ) ∧
          (∀ i : Fin (n + 1), stk.curve (t0 i) = C i)) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinit := initialOpenSplineState_spec n hn C cLeft cRight
  have hG := isUnit_openGaussianVarMatrix_of_min_sigma hn_pos hδ hσMin hsep hσ hdom
  refine ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_⟩
  · subst hk0; rw [openVarContinuationIterate_zero]; exact ⟨hinit.2.1, hinit.2.2.1⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [openVarContinuationIterate_succ]
    exact openVarContinuationStep_spec_of_isUnit (aSched m) N hN hG C _

/-- Closed-curve Bézier-initialized pipeline with per-point bandwidths `σ : Fin (n + 1) → ℝ` under
the `min_i σ_i` strict diagonal-dominance condition (`§3.1`–`§3.8`). -/
theorem closedVarSplinePipeline_spec (n : ℕ) {δ σMin : ℝ}
    (hδ : 0 ≤ δ) (hσMin : 0 < σMin) {σ t0 : Fin (n + 1) → ℝ}
    (htorus : ∀ i j : Fin (n + 1), i ≠ j → ∀ m : ℤ,
      δ ≤ |(t0 i - t0 j) / ((n + 1 : ℕ) : ℝ) + (m : ℝ)|)
    (hσ : ∀ j : Fin (n + 1), σMin ≤ σ j)
    (hdom : (n : ℝ) * (Real.exp (-σMin * δ ^ 2) * (1 + 2 / (1 - Real.exp (-σMin)))) < 1)
    (aSched : ℕ → ℝ) (N : ℕ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let L : ℝ := ((n + 1 : ℕ) : ℝ)
    let st₀ := initialClosedSplineState n C
    let stk := closedVarContinuationIterate L σ aSched N t0 C k st₀
    (k = 0 →
      stk.curve = closedCubicBezierSpline n C ∧
        ContDiff ℝ 2 stk.curve ∧
        Function.Periodic stk.curve L ∧
        (∀ i : Fin (n + 1), stk.curve (i.val : ℝ) = C i)) ∧
      (1 ≤ k →
        ContDiff ℝ ∞ stk.curve ∧
          Function.Periodic stk.curve L ∧
          stk.curve 0 = stk.curve L ∧
          stk.speed = curveSpeed stk.curve ∧
          Function.Periodic stk.speed L ∧
          stk.theta = curveClosedAngleLift stk.curve L ∧
          (∀ i : Fin (n + 1), stk.curve (t0 i) = C i)) := by
  dsimp only
  have hL : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hinit := initialClosedSplineState_spec n C
  have hG := isUnit_periodicGaussianVarMatrix_of_min_sigma hδ hσMin htorus hσ hdom
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ lt_of_lt_of_le hσMin (hσ j)
  refine ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_⟩
  · subst hk0; rw [closedVarContinuationIterate_zero]
    exact ⟨hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [closedVarContinuationIterate_succ]
    exact closedVarContinuationStep_spec_of_isUnit hL hσ_pos (aSched m) N hG C _

/-- Concrete non-uniform closed-curve benchmark on the non-circular ellipse `ellipseCurve` with
distinct per-point Gaussian bandwidths `σ = ![40, 50, 60, 70]` (`σMin = 40`, `δ = 1/4`): verifies
strict row diagonal dominance, `IsUnit`, and exact `C^∞` periodic interpolation after both
`closedVarContinuationStep` and `closedVarSpectralContinuationStep`. -/
theorem ellipse_nonUniform_closed_benchmark :
    let t0 : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ellipseCurve (t0 i)
    let σ : Fin 4 → ℝ := ![40, 50, 60, 70]
    let st₀ : ContinuationState :=
      { theta := ellipseAngle, speed := curveSpeed ellipseCurve, curve := ellipseCurve }
    let st₁ := closedVarContinuationStep 1 σ 4 8 t0 C st₀
    let γ₁ := closedVarSpectralContinuationStep 1 σ 4 8 (by omega) t0 C ellipseCurve
    σ 0 ≠ σ 1 ∧
      (periodicGaussianVarMatrix 1 σ t0).IsStrictlyRowDiagDominant ∧
      ContDiff ℝ ∞ st₁.curve ∧
      Function.Periodic st₁.curve 1 ∧
      (∀ i : Fin 4, st₁.curve (t0 i) = C i) ∧
      ContDiff ℝ ∞ γ₁ ∧
      Function.Periodic γ₁ 1 ∧
      (∀ i : Fin 4, γ₁ (t0 i) = C i) := by
  intro t0 C σ st₀ st₁ γ₁
  have hσ_ne : σ 0 ≠ σ 1 := by simp [σ]
  have hσ_min : ∀ j : Fin 4, (40 : ℝ) ≤ σ j := fun j ↦ by
    fin_cases j <;> simp [σ] <;> norm_num
  have hσ_pos : ∀ j : Fin 4, 0 < σ j := fun j ↦ lt_of_lt_of_le (by norm_num) (hσ_min j)
  have hsep : ∀ i j : Fin 4, i ≠ j → (1 / 4 : ℝ) ≤ |t0 i - t0 j| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢ <;> norm_num
  have hhi : ∀ i j : Fin 4, i ≠ j → |t0 i - t0 j| ≤ 1 - (1 / 4 : ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢ <;> norm_num
  have htorus : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, (1 / 4 : ℝ) ≤ |(t0 i - t0 j) / 1 + (k : ℝ)| := by
    intro i j hij k; rw [div_one]
    exact torus_sep_of_abs_bounds (by norm_num) (hsep i j hij) (hhi i j hij) k
  have hexp_per : Real.exp (-(40 : ℝ) * (1 / 4) ^ 2) ≤ 1 / 10 := by
    have h1 := exp_neg_le_inv_poly4 (x := 40 * (1 / 4) ^ 2) (by norm_num)
    have h2 : -(40 : ℝ) * (1 / 4) ^ 2 = -(40 * (1 / 4) ^ 2) := by ring
    rw [h2]; exact h1.trans (by norm_num)
  have hexp40 : Real.exp (-40 : ℝ) ≤ 1 / 41 :=
    (exp_neg_le_inv_one_add (x := 40) (by norm_num)).trans (by norm_num)
  have hdom : (3 : ℝ) * (Real.exp (-(40 : ℝ) * (1 / 4) ^ 2) *
      (1 + 2 / (1 - Real.exp (-40 : ℝ)))) < 1 := by
    have hden_pos : 0 < 1 - Real.exp (-40 : ℝ) := by linarith
    have hfrac_nonneg : 0 ≤ 1 + 2 / (1 - Real.exp (-40 : ℝ)) := by
      have : 0 ≤ 2 / (1 - Real.exp (-40 : ℝ)) := div_nonneg (by norm_num) hden_pos.le
      linarith
    have hfrac : 2 / (1 - Real.exp (-40 : ℝ)) ≤ 41 / 20 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have hprod : Real.exp (-(40 : ℝ) * (1 / 4) ^ 2) * (1 + 2 / (1 - Real.exp (-40 : ℝ))) ≤
        (1 / 10) * (1 + 41 / 20) :=
      mul_le_mul hexp_per (by linarith) hfrac_nonneg (by norm_num)
    linarith
  have hdd := isStrictlyRowDiagDominant_periodicGaussianVarMatrix (by norm_num) (by norm_num)
    htorus hσ_min hdom
  have hstep1 := closedVarContinuationStep_spec_of_isUnit zero_lt_one hσ_pos 4 8 hdd.isUnit C st₀
  have hstep2 := closedVarSpectralContinuationStep_spec_of_isUnit zero_lt_one hσ_pos 4 8
    (by omega) hdd.isUnit C ellipseCurve
  exact ⟨hσ_ne, hdd, hstep1.1, hstep1.2.1, hstep1.2.2.2.2.2.2, hstep2.1, hstep2.2.1, hstep2.2.2.2⟩

end PerPointContinuation

end Papers.arxiv_2301_04241
