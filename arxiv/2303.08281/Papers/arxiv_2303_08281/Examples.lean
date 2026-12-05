module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinten A. Graham, Frederic Marazzato,
   Peter R. Wolenski, "A Bisection Method to Solve The Elvis Problem With Convex Bounded
   Velocity Sets", arXiv:2303.08281v1, https://arxiv.org/abs/2303.08281v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08281.Problem
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytical Examples, Non-Uniqueness, and Reference Solutions

Formalization of the benchmark examples in Graham–Marazzato–Wolenski (*A bisection method to
solve the Elvis problem with convex bounded velocity sets*, `arXiv:2303.08281`):
elliptic velocity sets (Section 4.1), non-strictly convex non-uniqueness (Remark 2.2), and
explicit instantiations of Snell's Law and subgradient optimality.

## Main declarations

- `Papers.arxiv_2303_08281.ellipseF₀`, `Papers.arxiv_2303_08281.ellipseF₁`,
  `Papers.arxiv_2303_08281.ellipseX₀`, `Papers.arxiv_2303_08281.ellipseX₁`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_ellipseF₀`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_ellipseF₁`,
  `Papers.arxiv_2303_08281.strictConvex_ellipseF₀`,
  `Papers.arxiv_2303_08281.gauge_ellipseF₀`, `Papers.arxiv_2303_08281.gauge_ellipseF₁`,
  `Papers.arxiv_2303_08281.ellipse_elvisCost_eq`,
  `Papers.arxiv_2303_08281.existsUnique_isElvisSolution_ellipse`,
  `Papers.arxiv_2303_08281.ellipse_minimizer_bracket`.
- `Papers.arxiv_2303_08281.unitSquare`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_unitSquare`,
  `Papers.arxiv_2303_08281.gauge_unitSquare`,
  `Papers.arxiv_2303_08281.isElvisSolution_unitSquare_Icc`,
  `Papers.arxiv_2303_08281.exists_two_ne_isElvisSolution_unitSquare`.
- `Papers.arxiv_2303_08281.isElvisSolution_isotropic_vertical`,
  `Papers.arxiv_2303_08281.snellsLaw_isotropic_vertical`,
  `Papers.arxiv_2303_08281.isElvisSolution_isotropic_refraction`,
  `Papers.arxiv_2303_08281.snellsLaw_isotropic_refraction`,
  `Papers.arxiv_2303_08281.exists_subgradient_ellipse_minimizer`.

## Source correspondence

- Section 4.1 (`Algorithm.tex:295–315`): `ellipseF₀` (`ellipseF₀_def`), `ellipseF₁`
  (`ellipseF₁_def`), `ellipseX₀` (`ellipseX₀_def`), `ellipseX₁` (`ellipseX₁_def`),
  `isAdmissibleDynamics_ellipseF₀`, `isAdmissibleDynamics_ellipseF₁`, `strictConvex_ellipseF₀`,
  `gauge_ellipseF₀`, `gauge_ellipseF₁`, `ellipse_elvisCost_eq`,
  `existsUnique_isElvisSolution_ellipse`, `ellipse_minimizer_bracket` ($y^{\mathrm{ref}} = -0.401$).
- Remark 2.2 (`Algorithm.tex:186–188`): `unitSquare` (`unitSquare_def`),
  `isAdmissibleDynamics_unitSquare`, `gauge_unitSquare`, `isElvisSolution_unitSquare_Icc`,
  `isElvisSolution_unitSquare_iff`, `exists_two_ne_isElvisSolution_unitSquare`,
  `not_strictConvex_unitSquare`.
- Section 1 & Section 2 (`Algorithm.tex:156–210`): explicit instantiations of
  `snellsLaw_of_isotropic` and `isElvisSolution_iff_exists_subgradient`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2303_08281

private lemma finvec2_zero (a b : ℝ) : ![a, b] 0 = a := rfl

private lemma finvec2_one (a b : ℝ) : ![a, b] 1 = b := rfl

private lemma norm_sq_plane (v : EuclideanPlane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma norm_plane_eq_sqrt (v : EuclideanPlane) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← norm_sq_plane, Real.sqrt_sq (norm_nonneg _)]

/-! ### Section 4.1: Elliptic velocity sets and reference solution bracket -/

/-- Lower-half-plane elliptic velocity set
$F_0 = \{v \in \mathbb{R}^2 \mid v_0^2 + 4 v_1^2 \le 1\}$,
whose boundary is parametrized by $(\cos t, \tfrac{1}{2} \sin t)$. -/
def ellipseF₀ : Set EuclideanPlane := {v | v 0 ^ 2 + 4 * v 1 ^ 2 ≤ 1}

/-- Definitional unfolding of `ellipseF₀`. -/
theorem ellipseF₀_def : ellipseF₀ = {v : EuclideanPlane | v 0 ^ 2 + 4 * v 1 ^ 2 ≤ 1} := rfl

/-- Membership criterion for `ellipseF₀`. -/
@[simp, grind =]
theorem mem_ellipseF₀_iff {v : EuclideanPlane} : v ∈ ellipseF₀ ↔ v 0 ^ 2 + 4 * v 1 ^ 2 ≤ 1 :=
  Iff.rfl

/-- Upper-half-plane elliptic velocity set
$F_1 = \{v \in \mathbb{R}^2 \mid v_0^2 / 4 + v_1^2 \le 1\}$,
whose boundary is parametrized by $(2 \cos t, \sin t)$. -/
def ellipseF₁ : Set EuclideanPlane := {v | v 0 ^ 2 / 4 + v 1 ^ 2 ≤ 1}

/-- Definitional unfolding of `ellipseF₁`. -/
theorem ellipseF₁_def : ellipseF₁ = {v : EuclideanPlane | v 0 ^ 2 / 4 + v 1 ^ 2 ≤ 1} := rfl

/-- Membership criterion for `ellipseF₁`. -/
@[simp, grind =]
theorem mem_ellipseF₁_iff {v : EuclideanPlane} : v ∈ ellipseF₁ ↔ v 0 ^ 2 / 4 + v 1 ^ 2 ≤ 1 :=
  Iff.rfl

/-- Starting point $\mathbf{x}_0 = (-1, -1)$ for the elliptic velocity test case. -/
def ellipseX₀ : EuclideanPlane := !₂[-1, -1]

/-- Definitional unfolding of `ellipseX₀`. -/
theorem ellipseX₀_def : ellipseX₀ = !₂[-1, -1] := rfl

/-- `ellipseX₀` lies in the open lower half-plane `lowerHalfPlane`. -/
theorem ellipseX₀_mem_lowerHalfPlane : ellipseX₀ ∈ lowerHalfPlane := by
  rw [mem_lowerHalfPlane_iff, ellipseX₀_def]
  norm_num

/-- Target point $\mathbf{x}_1 = (1, 1)$ for the elliptic velocity test case. -/
def ellipseX₁ : EuclideanPlane := !₂[1, 1]

/-- Definitional unfolding of `ellipseX₁`. -/
theorem ellipseX₁_def : ellipseX₁ = !₂[1, 1] := rfl

/-- `ellipseX₁` lies in the open upper half-plane `upperHalfPlane`. -/
theorem ellipseX₁_mem_upperHalfPlane : ellipseX₁ ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff, ellipseX₁_def]
  norm_num

private noncomputable def ellipseMap₀ : EuclideanPlane →ₗ[ℝ] EuclideanPlane where
  toFun v := !₂[v 0, 2 * v 1]
  map_add' u v := by
    ext i
    fin_cases i
    · simp
    · simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
    · simp [mul_left_comm]

private lemma ellipseMap₀_apply_zero (v : EuclideanPlane) : ellipseMap₀ v 0 = v 0 := rfl

private lemma ellipseMap₀_apply_one (v : EuclideanPlane) : ellipseMap₀ v 1 = 2 * v 1 := rfl

private lemma norm_ellipseMap₀_sq (v : EuclideanPlane) :
    ‖ellipseMap₀ v‖ ^ 2 = v 0 ^ 2 + 4 * v 1 ^ 2 := by
  rw [norm_sq_plane, ellipseMap₀_apply_zero, ellipseMap₀_apply_one]
  ring

private lemma norm_ellipseMap₀ (v : EuclideanPlane) :
    ‖ellipseMap₀ v‖ = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  rw [← norm_ellipseMap₀_sq, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def ellipseSeminorm₀ : Seminorm ℝ EuclideanPlane :=
  (normSeminorm ℝ EuclideanPlane).comp ellipseMap₀

private lemma ellipseSeminorm₀_apply (v : EuclideanPlane) :
    ellipseSeminorm₀ v = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  simpa [ellipseSeminorm₀] using norm_ellipseMap₀ v

private lemma ellipseF₀_eq_setOf_seminorm : ellipseF₀ = {v | ellipseSeminorm₀ v ≤ 1} := by
  ext v
  rw [mem_ellipseF₀_iff, Set.mem_ofPred_eq, ellipseSeminorm₀_apply,
    Real.sqrt_le_iff]
  norm_num

private noncomputable def ellipseMap₁ : EuclideanPlane →ₗ[ℝ] EuclideanPlane where
  toFun v := !₂[v 0 / 2, v 1]
  map_add' u v := by
    ext i
    fin_cases i
    · simp [add_div]
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp [mul_div_assoc]
    · simp

private lemma ellipseMap₁_apply_zero (v : EuclideanPlane) : ellipseMap₁ v 0 = v 0 / 2 := rfl

private lemma ellipseMap₁_apply_one (v : EuclideanPlane) : ellipseMap₁ v 1 = v 1 := rfl

private lemma norm_ellipseMap₁_sq (v : EuclideanPlane) :
    ‖ellipseMap₁ v‖ ^ 2 = v 0 ^ 2 / 4 + v 1 ^ 2 := by
  rw [norm_sq_plane, ellipseMap₁_apply_zero, ellipseMap₁_apply_one]
  ring

private lemma norm_ellipseMap₁ (v : EuclideanPlane) :
    ‖ellipseMap₁ v‖ = Real.sqrt (v 0 ^ 2 / 4 + v 1 ^ 2) := by
  rw [← norm_ellipseMap₁_sq, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def ellipseSeminorm₁ : Seminorm ℝ EuclideanPlane :=
  (normSeminorm ℝ EuclideanPlane).comp ellipseMap₁

private lemma ellipseSeminorm₁_apply (v : EuclideanPlane) :
    ellipseSeminorm₁ v = Real.sqrt (v 0 ^ 2 / 4 + v 1 ^ 2) := by
  simpa [ellipseSeminorm₁] using norm_ellipseMap₁ v

private lemma ellipseF₁_eq_setOf_seminorm : ellipseF₁ = {v | ellipseSeminorm₁ v ≤ 1} := by
  ext v
  rw [mem_ellipseF₁_iff, Set.mem_ofPred_eq, ellipseSeminorm₁_apply,
    Real.sqrt_le_iff]
  norm_num

/-- `ellipseF₀` is an admissible dynamics set. -/
theorem isAdmissibleDynamics_ellipseF₀ : VariationalAnalysis.IsAdmissibleDynamics ellipseF₀ := by
  rw [ellipseF₀_eq_setOf_seminorm]
  refine VariationalAnalysis.isAdmissibleDynamics_setOf_seminorm_le_one ellipseSeminorm₀
    ⟨1, zero_lt_one, fun v ↦ ?_⟩ ⟨2, zero_lt_two, fun v ↦ ?_⟩
  · rw [one_mul, ellipseSeminorm₀_apply, norm_plane_eq_sqrt]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 1)])
  · rw [ellipseSeminorm₀_apply, norm_plane_eq_sqrt, ← Real.sqrt_sq zero_le_two,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])

/-- `ellipseF₁` is an admissible dynamics set. -/
theorem isAdmissibleDynamics_ellipseF₁ : VariationalAnalysis.IsAdmissibleDynamics ellipseF₁ := by
  rw [ellipseF₁_eq_setOf_seminorm]
  refine VariationalAnalysis.isAdmissibleDynamics_setOf_seminorm_le_one ellipseSeminorm₁
    ⟨1 / 2, by norm_num, fun v ↦ ?_⟩ ⟨1, zero_lt_one, fun v ↦ ?_⟩
  · rw [ellipseSeminorm₁_apply, norm_plane_eq_sqrt,
      show (1 / 2 : ℝ) * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) =
        Real.sqrt ((1 / 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  · rw [one_mul, ellipseSeminorm₁_apply, norm_plane_eq_sqrt]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 0)])

/-- `ellipseF₀` is strictly convex. -/
theorem strictConvex_ellipseF₀ : StrictConvex ℝ ellipseF₀ := by
  have hpre : ellipseF₀ = ellipseMap₀ ⁻¹' Metric.closedBall 0 1 := by
    ext v
    rw [mem_ellipseF₀_iff, Set.mem_preimage, mem_closedBall_zero_iff,
      ← sq_le_one_iff₀ (norm_nonneg _), norm_ellipseMap₀_sq]
  rw [hpre]
  refine (strictConvex_closedBall ℝ (0 : EuclideanPlane) 1).linear_preimage ellipseMap₀
    ellipseMap₀.continuous_of_finiteDimensional
    ((injective_iff_map_eq_zero ellipseMap₀).2 fun v hv ↦ ?_)
  have hsq : v 0 ^ 2 + 4 * v 1 ^ 2 = 0 := by
    rw [← norm_ellipseMap₀_sq, hv, norm_zero, zero_pow two_ne_zero]
  have hv0 : v 0 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  have hv1 : v 1 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  ext i
  fin_cases i <;> simp [hv0, hv1]

/-- `ellipseF₁` is strictly convex. -/
theorem strictConvex_ellipseF₁ : StrictConvex ℝ ellipseF₁ := by
  have hpre : ellipseF₁ = ellipseMap₁ ⁻¹' Metric.closedBall 0 1 := by
    ext v
    rw [mem_ellipseF₁_iff, Set.mem_preimage, mem_closedBall_zero_iff,
      ← sq_le_one_iff₀ (norm_nonneg _), norm_ellipseMap₁_sq]
  rw [hpre]
  refine (strictConvex_closedBall ℝ (0 : EuclideanPlane) 1).linear_preimage ellipseMap₁
    ellipseMap₁.continuous_of_finiteDimensional
    ((injective_iff_map_eq_zero ellipseMap₁).2 fun v hv ↦ ?_)
  have hsq : v 0 ^ 2 / 4 + v 1 ^ 2 = 0 := by
    rw [← norm_ellipseMap₁_sq, hv, norm_zero, zero_pow two_ne_zero]
  have hv0 : v 0 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  have hv1 : v 1 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  ext i
  fin_cases i <;> simp [hv0, hv1]

/-- Explicit Minkowski gauge formula for `ellipseF₀`. -/
theorem gauge_ellipseF₀ (v : EuclideanPlane) :
    gauge ellipseF₀ v = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  rw [ellipseF₀_eq_setOf_seminorm, VariationalAnalysis.gauge_setOf_seminorm_le_one,
    ellipseSeminorm₀_apply]

/-- Explicit Minkowski gauge formula for `ellipseF₁`. -/
theorem gauge_ellipseF₁ (v : EuclideanPlane) :
    gauge ellipseF₁ v = Real.sqrt (v 0 ^ 2 / 4 + v 1 ^ 2) := by
  rw [ellipseF₁_eq_setOf_seminorm, VariationalAnalysis.gauge_setOf_seminorm_le_one,
    ellipseSeminorm₁_apply]

/-- Parametric points $(\cos t, \tfrac{1}{2} \sin t)$ lie on the boundary of `ellipseF₀`. -/
theorem parametric_mem_ellipseF₀ (t : ℝ) :
    (!₂[Real.cos t, Real.sin t / 2] : EuclideanPlane) ∈ ellipseF₀ ∧
      gauge ellipseF₀ !₂[Real.cos t, Real.sin t / 2] = 1 := by
  have hsq : (!₂[Real.cos t, Real.sin t / 2] : EuclideanPlane) 0 ^ 2 +
      4 * (!₂[Real.cos t, Real.sin t / 2] : EuclideanPlane) 1 ^ 2 = 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.cos_sq_add_sin_sq t]
  refine ⟨?_, ?_⟩
  · rw [mem_ellipseF₀_iff, hsq]
  · rw [gauge_ellipseF₀, hsq, Real.sqrt_one]

/-- Parametric points $(2 \cos t, \sin t)$ lie on the boundary of `ellipseF₁`. -/
theorem parametric_mem_ellipseF₁ (t : ℝ) :
    (!₂[2 * Real.cos t, Real.sin t] : EuclideanPlane) ∈ ellipseF₁ ∧
      gauge ellipseF₁ !₂[2 * Real.cos t, Real.sin t] = 1 := by
  have hsq : (!₂[2 * Real.cos t, Real.sin t] : EuclideanPlane) 0 ^ 2 / 4 +
      (!₂[2 * Real.cos t, Real.sin t] : EuclideanPlane) 1 ^ 2 = 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.cos_sq_add_sin_sq t]
  refine ⟨?_, ?_⟩
  · rw [mem_ellipseF₁_iff, hsq]
  · rw [gauge_ellipseF₁, hsq, Real.sqrt_one]

/-- Explicit Elvis objective cost along the $x$-axis for the elliptic velocity test case. -/
theorem ellipse_elvisCost_eq (t : ℝ) :
    elvisCost ellipseF₀ ellipseF₁ ellipseX₀ ellipseX₁ !₂[t, 0] =
      Real.sqrt ((t + 1) ^ 2 + 4) + (1 / 2) * Real.sqrt ((1 - t) ^ 2 + 4) := by
  rw [elvisCost_def, gauge_ellipseF₀, gauge_ellipseF₁, ellipseX₀_def, ellipseX₁_def]
  have h0 : (!₂[t, 0] - !₂[-1, -1] : EuclideanPlane) 0 ^ 2 +
      4 * (!₂[t, 0] - !₂[-1, -1] : EuclideanPlane) 1 ^ 2 = (t + 1) ^ 2 + 4 := by
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : (!₂[1, 1] - !₂[t, 0] : EuclideanPlane) 0 ^ 2 / 4 +
      (!₂[1, 1] - !₂[t, 0] : EuclideanPlane) 1 ^ 2 = ((1 - t) ^ 2 + 4) / 4 := by
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h0, h1, Real.sqrt_div (by positivity), show Real.sqrt (4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], one_div_mul_eq_div]

/-- Existence and uniqueness of the solution to `(P)` for the elliptic test case. -/
theorem existsUnique_isElvisSolution_ellipse :
    ∃! y : EuclideanPlane,
      IsElvisSolution ellipseF₀ ellipseF₁ xAxisInterface ellipseX₀ ellipseX₁ y := by
  obtain ⟨y, hy⟩ := exists_isElvisSolution isAdmissibleDynamics_ellipseF₀
    isAdmissibleDynamics_ellipseF₁ (isClosed_horizontalSubspace 1) ⟨0, rfl⟩ ellipseX₀ ellipseX₁
  exact ⟨y, hy, fun y' hy' ↦ isElvisSolution_unique_of_strictConvex isAdmissibleDynamics_ellipseF₀
    isAdmissibleDynamics_ellipseF₁ strictConvex_ellipseF₀ ellipseX₀_mem_lowerHalfPlane hy' hy⟩

private noncomputable def ellipsePhi (t : ℝ) : ℝ :=
  Real.sqrt ((t + 1) ^ 2 + 4) + (1 / 2) * Real.sqrt ((1 - t) ^ 2 + 4)

private noncomputable def ellipseQuot (s : ℝ) : ℝ := s / Real.sqrt (s ^ 2 + 4)

private noncomputable def ellipsePhiDeriv (t : ℝ) : ℝ :=
  ellipseQuot (t + 1) + (1 / 2) * ellipseQuot (t - 1)

private lemma hasDerivAt_sqrt_sq_add_four (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 4)) (ellipseQuot s) s := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (4 : ℝ)
  have hne : s ^ 2 + 4 ≠ 0 := by positivity
  have hsq := hd.sqrt hne
  have hpos : 0 < Real.sqrt (s ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  convert hsq using 1
  dsimp only [ellipseQuot]
  field_simp [hpos.ne']

private lemma hasDerivAt_ellipseQuot (s : ℝ) :
    HasDerivAt ellipseQuot (4 / ((s ^ 2 + 4) * Real.sqrt (s ^ 2 + 4))) s := by
  have hpos : 0 < Real.sqrt (s ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + 4))
      ((1 * Real.sqrt (s ^ 2 + 4) - s * ellipseQuot s) / Real.sqrt (s ^ 2 + 4) ^ 2) s :=
    HasDerivAt.div (hasDerivAt_id s) (hasDerivAt_sqrt_sq_add_four s) hpos.ne'
  have hsq : Real.sqrt (s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have heq : (1 * Real.sqrt (s ^ 2 + 4) - s * ellipseQuot s) / Real.sqrt (s ^ 2 + 4) ^ 2 =
      4 / ((s ^ 2 + 4) * Real.sqrt (s ^ 2 + 4)) := by
    dsimp only [ellipseQuot]
    field_simp [hpos.ne']
    rw [hsq]
    ring
  rw [← heq]
  exact hdiv

private lemma strictMono_ellipseQuot : StrictMono ellipseQuot :=
  strictMono_of_hasDerivAt_pos hasDerivAt_ellipseQuot fun s ↦ by positivity

private lemma strictMono_ellipsePhiDeriv : StrictMono ellipsePhiDeriv := by
  intro t₁ t₂ ht
  dsimp only [ellipsePhiDeriv]
  exact add_lt_add (strictMono_ellipseQuot (by linarith))
    (mul_lt_mul_of_pos_left (strictMono_ellipseQuot (by linarith)) (by norm_num))

private lemma hasDerivAt_ellipsePhi (t : ℝ) :
    HasDerivAt ellipsePhi (ellipsePhiDeriv t) t := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x + 1) ^ 2 + 4)) (ellipseQuot (t + 1)) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_sqrt_sq_add_four (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
  have h₂ : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sqrt ((x - 1) ^ 2 + 4))
      ((1 / 2) * ellipseQuot (t - 1)) t := by
    have hcomp := (hasDerivAt_sqrt_sq_add_four (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)
    simpa [Function.comp_def] using hcomp.const_mul (1 / 2 : ℝ)
  have heq : ellipsePhi = fun x : ℝ ↦
      Real.sqrt ((x + 1) ^ 2 + 4) + (1 / 2 : ℝ) * Real.sqrt ((x - 1) ^ 2 + 4) := by
    ext x
    simp only [ellipsePhi, show (1 - x) ^ 2 = (x - 1) ^ 2 by ring]
  rw [heq]
  exact h₁.add h₂

private lemma ellipsePhiDeriv_lt_zero_iff {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    ellipsePhiDeriv t < 0 ↔
      3 * (t + 1) ^ 2 * (1 - t) ^ 2 + 16 * (t + 1) ^ 2 - 4 * (1 - t) ^ 2 < 0 := by
  have hA : 0 < Real.sqrt ((t + 1) ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < Real.sqrt ((1 - t) ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((t - 1) ^ 2 + 4) = Real.sqrt ((1 - t) ^ 2 + 4) := by
    rw [show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
  have heq : ellipsePhiDeriv t =
      (2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) - (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4)) /
        (2 * Real.sqrt ((t + 1) ^ 2 + 4) * Real.sqrt ((1 - t) ^ 2 + 4)) := by
    dsimp only [ellipsePhiDeriv, ellipseQuot]
    rw [hsq]
    field_simp [hA.ne', hB.ne']
    ring
  rw [heq, div_neg_iff]
  have hden : 0 < 2 * Real.sqrt ((t + 1) ^ 2 + 4) * Real.sqrt ((1 - t) ^ 2 + 4) := by positivity
  have hsub : 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) -
      (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) < 0 ↔
      2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) < (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) :=
    sub_neg
  have hlhs_pos : 0 < 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) := by
    have : 0 < t + 1 := by linarith
    positivity
  have hrhs_pos : 0 < (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) := by
    have : 0 < 1 - t := by linarith
    positivity
  have hsq_lt : 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) < (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) ↔
      (2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4)) ^ 2 <
        ((1 - t) * Real.sqrt ((t + 1) ^ 2 + 4)) ^ 2 := by
    constructor
    · intro h
      exact sq_lt_sq' (by linarith) h
    · intro h
      nlinarith
  have hpoly : (2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4)) ^ 2 -
      ((1 - t) * Real.sqrt ((t + 1) ^ 2 + 4)) ^ 2 =
      3 * (t + 1) ^ 2 * (1 - t) ^ 2 + 16 * (t + 1) ^ 2 - 4 * (1 - t) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hnum, hden'⟩)
    · exact absurd hneg hden.not_gt
    · rw [← hpoly, sub_neg]
      exact hsq_lt.1 (hsub.1 hnum)
  · intro h
    refine Or.inr ⟨hsub.2 (hsq_lt.2 ?_), hden⟩
    linarith [hpoly]

private lemma zero_lt_ellipsePhiDeriv_iff {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    0 < ellipsePhiDeriv t ↔
      0 < 3 * (t + 1) ^ 2 * (1 - t) ^ 2 + 16 * (t + 1) ^ 2 - 4 * (1 - t) ^ 2 := by
  have hA : 0 < Real.sqrt ((t + 1) ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < Real.sqrt ((1 - t) ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((t - 1) ^ 2 + 4) = Real.sqrt ((1 - t) ^ 2 + 4) := by
    rw [show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
  have heq : ellipsePhiDeriv t =
      (2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) - (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4)) /
        (2 * Real.sqrt ((t + 1) ^ 2 + 4) * Real.sqrt ((1 - t) ^ 2 + 4)) := by
    dsimp only [ellipsePhiDeriv, ellipseQuot]
    rw [hsq]
    field_simp [hA.ne', hB.ne']
    ring
  rw [heq, div_pos_iff]
  have hden : 0 < 2 * Real.sqrt ((t + 1) ^ 2 + 4) * Real.sqrt ((1 - t) ^ 2 + 4) := by positivity
  have hsub : 0 < 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) -
      (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) ↔
      (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) < 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) :=
    sub_pos
  have hlhs_pos : 0 < 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) := by
    have : 0 < t + 1 := by linarith
    positivity
  have hsq_lt : (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) < 2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4) ↔
      ((1 - t) * Real.sqrt ((t + 1) ^ 2 + 4)) ^ 2 <
        (2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4)) ^ 2 := by
    constructor
    · intro h
      have hrhs_pos : 0 < (1 - t) * Real.sqrt ((t + 1) ^ 2 + 4) := by
        have : 0 < 1 - t := by linarith
        positivity
      exact sq_lt_sq' (by linarith) h
    · intro h
      nlinarith
  have hpoly : (2 * (t + 1) * Real.sqrt ((1 - t) ^ 2 + 4)) ^ 2 -
      ((1 - t) * Real.sqrt ((t + 1) ^ 2 + 4)) ^ 2 =
      3 * (t + 1) ^ 2 * (1 - t) ^ 2 + 16 * (t + 1) ^ 2 - 4 * (1 - t) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hneg⟩)
    · rw [← hpoly, sub_pos]
      exact hsq_lt.1 (hsub.1 hnum)
    · exact absurd hneg hden.not_gt
  · intro h
    refine Or.inl ⟨hsub.2 (hsq_lt.2 ?_), hden⟩
    linarith [hpoly]

/-- Rigorous enclosure for the unique elliptic Elvis minimizer: its $x$-coordinate lies in
`(-0.402, -0.401)`, certifying the numerical reference $y^{\mathrm{ref}} = -0.401$ to within
$10^{-3}$. -/
theorem ellipse_minimizer_bracket {y : EuclideanPlane}
    (hy : IsElvisSolution ellipseF₀ ellipseF₁ xAxisInterface ellipseX₀ ellipseX₁ y) :
    y 0 ∈ Set.Ioo (-402 / 1000 : ℝ) (-401 / 1000) ∧
      |y 0 - (-401 / 1000 : ℝ)| < 1 / 1000 := by
  have hy_eq : y = !₂[y 0, 0] := by
    ext i
    fin_cases i
    · rfl
    · simpa using (mem_xAxisInterface_iff.1 hy.1)
  have hmin : IsLocalMin ellipsePhi (y 0) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change ellipsePhi (y 0) ≤ ellipsePhi t
    dsimp only [ellipsePhi]
    rw [← ellipse_elvisCost_eq (y 0), ← ellipse_elvisCost_eq t, ← hy_eq]
    exact hy.2 (show (!₂[t, 0] : EuclideanPlane) ∈ xAxisInterface by simp)
  have hderiv0 : ellipsePhiDeriv (y 0) = 0 :=
    hmin.hasDerivAt_eq_zero (hasDerivAt_ellipsePhi (y 0))
  have hleft : ellipsePhiDeriv (-402 / 1000 : ℝ) < 0 := by
    rw [ellipsePhiDeriv_lt_zero_iff (by norm_num) (by norm_num)]
    norm_num
  have hright : 0 < ellipsePhiDeriv (-401 / 1000 : ℝ) := by
    rw [zero_lt_ellipsePhiDeriv_iff (by norm_num) (by norm_num)]
    norm_num
  have hlt1 : (-402 / 1000 : ℝ) < y 0 :=
    strictMono_ellipsePhiDeriv.lt_iff_lt.1 (by linarith)
  have hlt2 : y 0 < (-401 / 1000 : ℝ) :=
    strictMono_ellipsePhiDeriv.lt_iff_lt.1 (by linarith)
  refine ⟨⟨hlt1, hlt2⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-! ### Remark 2.2: Non-uniqueness for non-strictly convex velocity sets -/

/-- Unit-square velocity set $[-1, 1]^2 = \{v \in \mathbb{R}^2 \mid \max(|v_0|, |v_1|) \le 1\}$. -/
def unitSquare : Set EuclideanPlane := {v | max |v 0| |v 1| ≤ 1}

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def : unitSquare = {v : EuclideanPlane | max |v 0| |v 1| ≤ 1} := rfl

/-- Membership criterion for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {v : EuclideanPlane} : v ∈ unitSquare ↔ max |v 0| |v 1| ≤ 1 := Iff.rfl

private noncomputable def unitSquareSeminorm : Seminorm ℝ EuclideanPlane where
  toFun v := max |v 0| |v 1|
  map_zero' := by simp
  add_le' u v := by
    simp only [PiLp.add_apply, max_le_iff]
    exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
      (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩
  neg' v := by simp
  smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
      ← mul_max_of_nonneg _ _ (abs_nonneg c)]

private lemma unitSquareSeminorm_apply (v : EuclideanPlane) :
    unitSquareSeminorm v = max |v 0| |v 1| := rfl

private lemma unitSquare_eq_setOf_seminorm : unitSquare = {v | unitSquareSeminorm v ≤ 1} := rfl

/-- `unitSquare` is an admissible dynamics set. -/
theorem isAdmissibleDynamics_unitSquare : VariationalAnalysis.IsAdmissibleDynamics unitSquare := by
  rw [unitSquare_eq_setOf_seminorm]
  refine VariationalAnalysis.isAdmissibleDynamics_setOf_seminorm_le_one unitSquareSeminorm
    ⟨1 / 2, by norm_num, fun v ↦ ?_⟩ ⟨1, zero_lt_one, fun v ↦ ?_⟩
  · have hm0 : |v 0| ≤ unitSquareSeminorm v := le_max_left _ _
    have hm1 : |v 1| ≤ unitSquareSeminorm v := le_max_right _ _
    have hsq : ‖v‖ ^ 2 ≤ (2 * unitSquareSeminorm v) ^ 2 := by
      rw [norm_sq_plane]
      have h0 : v 0 ^ 2 ≤ unitSquareSeminorm v ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v 0)]) hm0
      have h1 : v 1 ^ 2 ≤ unitSquareSeminorm v ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v 1)]) hm1
      nlinarith [sq_nonneg (unitSquareSeminorm v)]
    have hle : ‖v‖ ≤ 2 * unitSquareSeminorm v :=
      le_of_sq_le_sq hsq (mul_nonneg zero_le_two (le_trans (abs_nonneg _) hm0))
    linarith
  · rw [one_mul, unitSquareSeminorm_apply, norm_plane_eq_sqrt, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 1)])
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 0)])

/-- Explicit Minkowski gauge formula for `unitSquare`. -/
theorem gauge_unitSquare (v : EuclideanPlane) : gauge unitSquare v = max |v 0| |v 1| := by
  rw [unitSquare_eq_setOf_seminorm, VariationalAnalysis.gauge_setOf_seminorm_le_one,
    unitSquareSeminorm_apply]

/-- `unitSquare` is not strictly convex. -/
theorem not_strictConvex_unitSquare : ¬ StrictConvex ℝ unitSquare := by
  intro hsc
  have hx : (!₂[-1, 1] : EuclideanPlane) ∈ unitSquare := by
    rw [mem_unitSquare_iff]
    norm_num
  have hy : (!₂[1, 1] : EuclideanPlane) ∈ unitSquare := by
    rw [mem_unitSquare_iff]
    norm_num
  have hne : (!₂[-1, 1] : EuclideanPlane) ≠ !₂[1, 1] := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanPlane ↦ z 0) h
    norm_num at h0
  have hint : ((1 / 2 : ℝ) • (!₂[-1, 1] : EuclideanPlane) +
      (1 / 2 : ℝ) • (!₂[1, 1] : EuclideanPlane)) ∈ interior unitSquare :=
    hsc hx hy hne (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hmid : (1 / 2 : ℝ) • (!₂[-1, 1] : EuclideanPlane) +
      (1 / 2 : ℝ) • (!₂[1, 1] : EuclideanPlane) = !₂[0, 1] := by
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
  rw [hmid] at hr
  have hout : (!₂[0, 1 + r / 2] : EuclideanPlane) ∈ Metric.ball (!₂[0, 1] : EuclideanPlane) r := by
    rw [Metric.mem_ball, dist_eq_norm, norm_plane_eq_sqrt]
    simp only [PiLp.sub_apply, finvec2_zero, finvec2_one, sub_self, zero_pow two_ne_zero, zero_add,
      add_sub_cancel_left]
    rw [Real.sqrt_sq (half_pos hrpos).le]
    exact half_lt_self hrpos
  have hmem := mem_unitSquare_iff.1 (hr hout)
  simp only [finvec2_zero, abs_zero, finvec2_one, max_le_iff] at hmem
  have hlt : (1 : ℝ) < 1 + r / 2 := by linarith
  linarith [le_abs_self (1 + r / 2), hmem.2]

private lemma gauge_unitSquare_sub_xAxis (a b : ℝ) {y : EuclideanPlane} (hy : y 1 = 0) :
    gauge unitSquare (y - !₂[a, b]) = max |y 0 - a| |b| := by
  rw [gauge_unitSquare]
  have h0 : (y - (!₂[a, b] : EuclideanPlane)) 0 = y 0 - a := rfl
  have h1 : (y - (!₂[a, b] : EuclideanPlane)) 1 = -b := by
    simp only [PiLp.sub_apply, hy, zero_sub, finvec2_one]
  rw [h0, h1, abs_neg]

private lemma gauge_unitSquare_xAxis_sub (a b : ℝ) {y : EuclideanPlane} (hy : y 1 = 0) :
    gauge unitSquare (!₂[a, b] - y) = max |a - y 0| |b| := by
  rw [gauge_unitSquare]
  have h0 : ((!₂[a, b] : EuclideanPlane) - y) 0 = a - y 0 := rfl
  have h1 : ((!₂[a, b] : EuclideanPlane) - y) 1 = b := by
    simp only [PiLp.sub_apply, hy, sub_zero, finvec2_one]
  rw [h0, h1]

private lemma elvisCost_unitSquare_xAxis {y : EuclideanPlane} (hy : y 1 = 0) :
    elvisCost unitSquare unitSquare !₂[0, -1] !₂[0, 1] y = 2 * max |y 0| 1 := by
  rw [elvisCost_def, gauge_unitSquare_sub_xAxis 0 (-1) hy, gauge_unitSquare_xAxis_sub 0 1 hy]
  simp only [sub_zero, zero_sub, abs_neg, abs_one]
  ring

/-- Every point `(t, 0)` with `t ∈ [-1, 1]` solves `(P)` for `unitSquare` velocity sets and
endpoints `(0, -1)` and `(0, 1)`. -/
theorem isElvisSolution_unitSquare_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    IsElvisSolution unitSquare unitSquare xAxisInterface !₂[0, -1] !₂[0, 1] !₂[t, 0] := by
  rw [isElvisSolution_iff]
  refine ⟨by simp, fun y hy ↦ ?_⟩
  change elvisCost unitSquare unitSquare !₂[0, -1] !₂[0, 1] !₂[t, 0] ≤
    elvisCost unitSquare unitSquare !₂[0, -1] !₂[0, 1] y
  rw [elvisCost_unitSquare_xAxis (y := !₂[t, 0]) rfl, elvisCost_unitSquare_xAxis hy]
  have htabs : max |(!₂[t, 0] : EuclideanPlane) 0| 1 = 1 :=
    max_eq_right (abs_le.2 ⟨ht.1, ht.2⟩)
  rw [htabs]
  linarith [le_max_right |y 0| (1 : ℝ)]

/-- Exact characterization of the full solution set for the `unitSquare` non-uniqueness example:
`y` solves `(P)` iff `y 1 = 0` and `y 0 ∈ [-1, 1]`. -/
theorem isElvisSolution_unitSquare_iff (y : EuclideanPlane) :
    IsElvisSolution unitSquare unitSquare xAxisInterface !₂[0, -1] !₂[0, 1] y ↔
      y 1 = 0 ∧ y 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · intro hy
    have hy1 : y 1 = 0 := hy.1
    refine ⟨hy1, ?_⟩
    have hle : elvisCost unitSquare unitSquare !₂[0, -1] !₂[0, 1] y ≤
        elvisCost unitSquare unitSquare !₂[0, -1] !₂[0, 1] !₂[0, 0] :=
      hy.2 (show (!₂[0, 0] : EuclideanPlane) ∈ xAxisInterface by simp)
    rw [elvisCost_unitSquare_xAxis hy1, elvisCost_unitSquare_xAxis (y := !₂[0, 0]) rfl] at hle
    have h00 : max |(!₂[0, 0] : EuclideanPlane) 0| 1 = 1 := by
      simp
    rw [h00] at hle
    exact abs_le.1 (le_trans (le_max_left _ _) (by linarith))
  · rintro ⟨hy1, hy0⟩
    have hy_eq : y = !₂[y 0, 0] := by
      ext i
      fin_cases i <;> simp [hy1]
    rw [hy_eq]
    exact isElvisSolution_unitSquare_Icc hy0

/-- Non-uniqueness witness for `unitSquare`: `(0, 0)` and `(1, 0)` are distinct solutions. -/
theorem exists_two_ne_isElvisSolution_unitSquare :
    ∃ y₁ y₂ : EuclideanPlane,
      IsElvisSolution unitSquare unitSquare xAxisInterface !₂[0, -1] !₂[0, 1] y₁ ∧
      IsElvisSolution unitSquare unitSquare xAxisInterface !₂[0, -1] !₂[0, 1] y₂ ∧
      y₁ ≠ y₂ := by
  refine ⟨!₂[0, 0], !₂[1, 0], isElvisSolution_unitSquare_Icc (by norm_num),
    isElvisSolution_unitSquare_Icc (by norm_num), fun h ↦ ?_⟩
  have h0 := congrArg (fun z : EuclideanPlane ↦ z 0) h
  norm_num at h0

/-! ### Joint intended-domain non-vacuity instantiations -/

/-- Vertical-ray isotropic Elvis solution for `r₀ = 1`, `r₁ = 2`, `x₀ = (0, -1)`, `x₁ = (0, 1)`,
and `y = (0, 0)`. -/
theorem isElvisSolution_isotropic_vertical :
    IsElvisSolution (isotropicBall 1) (isotropicBall 2) xAxisInterface
      !₂[0, -1] !₂[0, 1] !₂[0, 0] := by
  rw [isElvisSolution_iff]
  refine ⟨by simp, fun z hz ↦ ?_⟩
  have hz1 : z 1 = 0 := hz
  change elvisCost (isotropicBall 1) (isotropicBall 2) !₂[0, -1] !₂[0, 1] !₂[0, 0] ≤
    elvisCost (isotropicBall 1) (isotropicBall 2) !₂[0, -1] !₂[0, 1] z
  simp_rw [elvisCost_def, isotropicBall_def,
    gauge_closedBall zero_le_one, gauge_closedBall (by norm_num : (0 : ℝ) ≤ 2)]
  have hn0 : 1 ≤ ‖z - (!₂[0, -1] : EuclideanPlane)‖ := by
    have hsq : 1 ≤ ‖z - (!₂[0, -1] : EuclideanPlane)‖ ^ 2 := by
      rw [norm_sq_plane]
      have h1 : (z - (!₂[0, -1] : EuclideanPlane)) 1 = 1 := by
        simp only [PiLp.sub_apply, hz1, finvec2_one, sub_neg_eq_add, zero_add]
      rw [h1, one_pow]
      linarith [sq_nonneg ((z - (!₂[0, -1] : EuclideanPlane)) 0)]
    nlinarith [norm_nonneg (z - (!₂[0, -1] : EuclideanPlane))]
  have hn1 : 1 ≤ ‖(!₂[0, 1] : EuclideanPlane) - z‖ := by
    have hsq : 1 ≤ ‖(!₂[0, 1] : EuclideanPlane) - z‖ ^ 2 := by
      rw [norm_sq_plane]
      have h1 : ((!₂[0, 1] : EuclideanPlane) - z) 1 = 1 := by
        simp only [PiLp.sub_apply, hz1, finvec2_one, sub_zero]
      rw [h1, one_pow]
      linarith [sq_nonneg (((!₂[0, 1] : EuclideanPlane) - z) 0)]
    nlinarith [norm_nonneg ((!₂[0, 1] : EuclideanPlane) - z)]
  have h00 : ‖(!₂[0, 0] : EuclideanPlane) - !₂[0, -1]‖ = 1 := by
    rw [norm_plane_eq_sqrt]
    simp
  have h01 : ‖(!₂[0, 1] : EuclideanPlane) - !₂[0, 0]‖ = 1 := by
    rw [norm_plane_eq_sqrt]
    simp
  rw [h00, h01]
  linarith

/-- Concrete instantiation of `snellsLaw_of_isotropic` on the vertical-ray problem (`r₀ = 1`,
`r₁ = 2`, `x₀ = (0, -1)`, `x₁ = (0, 1)`, `y = (0, 0)`). -/
theorem snellsLaw_isotropic_vertical :
    ∃ θ₀ θ₁ : ℝ,
      Real.sin θ₀ = 0 ∧ Real.cos θ₀ = 1 ∧
      Real.sin θ₁ = 0 ∧ Real.cos θ₁ = 1 ∧
      Real.sin θ₀ / 1 = Real.sin θ₁ / 2 := by
  have hx₀ : (!₂[0, -1] : EuclideanPlane) ∈ lowerHalfPlane := by
    rw [mem_lowerHalfPlane_iff]
    norm_num
  have hx₁ : (!₂[0, 1] : EuclideanPlane) ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]
    norm_num
  obtain ⟨_, θ₀, θ₁, hs₀, hc₀, hs₁, hc₁, hsnell⟩ :=
    snellsLaw_of_isotropic zero_lt_one zero_lt_two hx₀ hx₁ isElvisSolution_isotropic_vertical
  have hn0 : ‖(!₂[0, 0] : EuclideanPlane) - !₂[0, -1]‖ = 1 := by
    rw [norm_plane_eq_sqrt]
    simp
  have hn1 : ‖(!₂[0, 1] : EuclideanPlane) - !₂[0, 0]‖ = 1 := by
    rw [norm_plane_eq_sqrt]
    simp
  refine ⟨θ₀, θ₁, ?_, ?_, ?_, ?_, hsnell⟩ <;> simp_all

/-- Oblique-refraction isotropic Elvis solution (`r₀ = 3`, `r₁ = 4`, `x₀ = (0, -4)`,
`x₁ = (7, 3)`, `y = (3, 0)`), forming two `(3, 4, 5)` right triangles with nontrivial incidence
angles `sin θ₀ = 3/5` and `sin θ₁ = 4/5`. -/
theorem isElvisSolution_isotropic_refraction :
    IsElvisSolution (isotropicBall 3) (isotropicBall 4) xAxisInterface
      !₂[0, -4] !₂[7, 3] !₂[3, 0] := by
  have hF₀ := isAdmissibleDynamics_isotropicBall (r := 3) (by norm_num)
  have hF₁ := isAdmissibleDynamics_isotropicBall (r := 4) (by norm_num)
  rw [xAxisInterface_eq_horizontalSubspace,
    isElvisSolution_iff_exists_subgradient hF₀ hF₁ (convex_horizontalSubspace 1),
    ← xAxisInterface_eq_horizontalSubspace]
  refine ⟨by simp, ?_⟩
  let w₀ : EuclideanPlane := !₂[1 / 5, 4 / 15]
  let w₁ : EuclideanPlane := !₂[1 / 5, 3 / 20]
  let ζ₀ : StrongDual ℝ EuclideanPlane := InnerProductSpace.toDual ℝ EuclideanPlane w₀
  let ζ₁ : StrongDual ℝ EuclideanPlane := -(InnerProductSpace.toDual ℝ EuclideanPlane w₁)
  have hw₀_norm : ‖w₀‖ = 1 / 3 := by
    rw [norm_plane_eq_sqrt]
    simp only [w₀, finvec2_zero, finvec2_one]
    rw [show (1 / 5 : ℝ) ^ 2 + (4 / 15) ^ 2 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw₁_norm : ‖w₁‖ = 1 / 4 := by
    rw [norm_plane_eq_sqrt]
    simp only [w₁, finvec2_zero, finvec2_one]
    rw [show (1 / 5 : ℝ) ^ 2 + (3 / 20) ^ 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hζ₀_pol : ζ₀ ∈ VariationalAnalysis.oneSidedPolar (isotropicBall 3) := by
    intro v hv
    rw [mem_isotropicBall_iff] at hv
    have hinner : ζ₀ v = inner ℝ w₀ v := InnerProductSpace.toDual_apply_apply
    rw [hinner]
    calc inner ℝ w₀ v ≤ ‖w₀‖ * ‖v‖ := real_inner_le_norm w₀ v
      _ ≤ (1 / 3) * 3 := by
        rw [hw₀_norm]
        exact mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = 1 := by norm_num
  have hζ₁_pol : -ζ₁ ∈ VariationalAnalysis.oneSidedPolar (isotropicBall 4) := by
    intro v hv
    rw [mem_isotropicBall_iff] at hv
    have hinner : (-ζ₁) v = inner ℝ w₁ v := by
      simp only [ζ₁, neg_neg, InnerProductSpace.toDual_apply_apply]
    rw [hinner]
    calc inner ℝ w₁ v ≤ ‖w₁‖ * ‖v‖ := real_inner_le_norm w₁ v
      _ ≤ (1 / 4) * 4 := by
        rw [hw₁_norm]
        exact mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = 1 := by norm_num
  have hζ₀_eq : ζ₀ (!₂[3, 0] - !₂[0, -4]) = gauge (isotropicBall 3) (!₂[3, 0] - !₂[0, -4]) := by
    rw [isotropicBall_def, gauge_closedBall (by norm_num : (0 : ℝ) ≤ 3)]
    have hn : ‖(!₂[3, 0] : EuclideanPlane) - !₂[0, -4]‖ = 5 := by
      rw [norm_plane_eq_sqrt]
      simp only [PiLp.sub_apply, finvec2_zero, finvec2_one]
      rw [show (3 - 0 : ℝ) ^ 2 + (0 - -4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hin : ζ₀ (!₂[3, 0] - !₂[0, -4]) = 5 / 3 := by
      have hinner : ζ₀ (!₂[3, 0] - !₂[0, -4]) = inner ℝ w₀ (!₂[3, 0] - !₂[0, -4]) :=
        InnerProductSpace.toDual_apply_apply
      rw [hinner, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [w₀, PiLp.sub_apply, finvec2_zero, finvec2_one, RCLike.inner_apply, conj_trivial]
      norm_num
    rw [hn, hin]
  have hζ₁_eq : (-ζ₁) (!₂[7, 3] - !₂[3, 0]) = gauge (isotropicBall 4) (!₂[7, 3] - !₂[3, 0]) := by
    rw [isotropicBall_def, gauge_closedBall (by norm_num : (0 : ℝ) ≤ 4)]
    have hn : ‖(!₂[7, 3] : EuclideanPlane) - !₂[3, 0]‖ = 5 := by
      rw [norm_plane_eq_sqrt]
      simp only [PiLp.sub_apply, finvec2_zero, finvec2_one]
      rw [show (7 - 3 : ℝ) ^ 2 + (3 - 0) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hin : (-ζ₁) (!₂[7, 3] - !₂[3, 0]) = 5 / 4 := by
      have hinner : (-ζ₁) (!₂[7, 3] - !₂[3, 0]) = inner ℝ w₁ (!₂[7, 3] - !₂[3, 0]) := by
        simp only [ζ₁, neg_neg, InnerProductSpace.toDual_apply_apply]
      rw [hinner, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [w₁, PiLp.sub_apply, finvec2_zero, finvec2_one, RCLike.inner_apply, conj_trivial]
      norm_num
    rw [hn, hin]
  have hN : ζ₀ + ζ₁ ∈ -VariationalAnalysis.dualNormalCone xAxisInterface !₂[3, 0] := by
    rw [Set.mem_neg, neg_mem_dualNormalCone_xAxisInterface_iff (by simp) (ζ₀ + ζ₁)]
    have h0 : (ζ₀ + ζ₁) (EuclideanSpace.single 0 1) =
        inner ℝ w₀ (EuclideanSpace.single 0 1) - inner ℝ w₁ (EuclideanSpace.single 0 1) := by
      change ζ₀ (EuclideanSpace.single 0 1) + ζ₁ (EuclideanSpace.single 0 1) = _
      simp only [ζ₀, ζ₁, neg_apply, InnerProductSpace.toDual_apply_apply]
      ring
    rw [h0, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [w₀, w₁, EuclideanSpace.single]
  refine ⟨ζ₀, ζ₁,
    (VariationalAnalysis.mem_subdifferential_gauge_iff hF₀).2 ⟨hζ₀_pol, hζ₀_eq⟩,
    (VariationalAnalysis.mem_subdifferential_gauge_iff hF₁).2 ⟨hζ₁_pol, hζ₁_eq⟩, hN⟩

/-- Oblique-refraction instantiation of `snellsLaw_of_isotropic` (`r₀ = 3`, `r₁ = 4`), verifying
distinct incidence angles `sin θ₀ = 3/5 ≠ 4/5 = sin θ₁` with `sin θ₀ / 3 = sin θ₁ / 4 = 1/5`. -/
theorem snellsLaw_isotropic_refraction :
    ∃ θ₀ θ₁ : ℝ,
      Real.sin θ₀ = 3 / 5 ∧ Real.cos θ₀ = 4 / 5 ∧
      Real.sin θ₁ = 4 / 5 ∧ Real.cos θ₁ = 3 / 5 ∧
      Real.sin θ₀ / 3 = Real.sin θ₁ / 4 := by
  have hx₀ : (!₂[0, -4] : EuclideanPlane) ∈ lowerHalfPlane := by
    rw [mem_lowerHalfPlane_iff]
    norm_num
  have hx₁ : (!₂[7, 3] : EuclideanPlane) ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]
    norm_num
  obtain ⟨_, θ₀, θ₁, hs₀, hc₀, hs₁, hc₁, hsnell⟩ :=
    snellsLaw_of_isotropic (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 4) hx₀ hx₁
      isElvisSolution_isotropic_refraction
  have hn0 : ‖(!₂[3, 0] : EuclideanPlane) - !₂[0, -4]‖ = 5 := by
    rw [norm_plane_eq_sqrt]
    simp only [PiLp.sub_apply, finvec2_zero, finvec2_one]
    rw [show (3 - 0 : ℝ) ^ 2 + (0 - -4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn1 : ‖(!₂[7, 3] : EuclideanPlane) - !₂[3, 0]‖ = 5 := by
    rw [norm_plane_eq_sqrt]
    simp only [PiLp.sub_apply, finvec2_zero, finvec2_one]
    rw [show (7 - 3 : ℝ) ^ 2 + (3 - 0) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨θ₀, θ₁, ?_, ?_, ?_, ?_, hsnell⟩
  · rw [hs₀, hn0]; norm_num
  · rw [hc₀, hn0]; norm_num
  · rw [hs₁, hn1]; norm_num
  · rw [hc₁, hn1]; norm_num

/-- Instantiation of `isElvisSolution_iff_exists_subgradient` and optimal velocity properties at
the unique minimizer `y*` of the elliptic velocity problem (`ellipseF₀`, `ellipseF₁`). -/
theorem exists_subgradient_ellipse_minimizer :
    ∃! y : EuclideanPlane,
      IsElvisSolution ellipseF₀ ellipseF₁ xAxisInterface ellipseX₀ ellipseX₁ y ∧
      y ∈ xAxisInterface ∧
      y 0 ∈ Set.Ioo (-402 / 1000 : ℝ) (-401 / 1000) ∧
      ∃ ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane,
        ζ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
          (fun z ↦ (gauge ellipseF₀ z : EReal)) (y - ellipseX₀) ∧
        -ζ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
          (fun z ↦ (gauge ellipseF₁ z : EReal)) (ellipseX₁ - y) ∧
        ζ₀ + ζ₁ ∈ -VariationalAnalysis.dualNormalCone xAxisInterface y ∧
        (ζ₀ + ζ₁) (EuclideanSpace.single 0 1) = 0 ∧
        (gauge ellipseF₀ (y - ellipseX₀))⁻¹ • (y - ellipseX₀) ∈ ellipseF₀ ∧
        (gauge ellipseF₁ (ellipseX₁ - y))⁻¹ • (ellipseX₁ - y) ∈ ellipseF₁ := by
  obtain ⟨y, hy, hyuniq⟩ := existsUnique_isElvisSolution_ellipse
  obtain ⟨hyI, ζ₀, ζ₁, hζ₀, hζ₁, hN⟩ :=
    (isElvisSolution_iff_exists_subgradient isAdmissibleDynamics_ellipseF₀
      isAdmissibleDynamics_ellipseF₁ (convex_horizontalSubspace 1) ellipseX₀ ellipseX₁ y).1 hy
  have hne₀ : y - ellipseX₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : EuclideanPlane ↦ z 1) h0
    have hy1 : y 1 = 0 := hyI
    have hx01 : ellipseX₀ 1 < 0 := ellipseX₀_mem_lowerHalfPlane
    simp only [PiLp.sub_apply, hy1, zero_sub, PiLp.zero_apply] at h1
    linarith
  have hne₁ : ellipseX₁ - y ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : EuclideanPlane ↦ z 1) h0
    have hy1 : y 1 = 0 := hyI
    have hx11 : 0 < ellipseX₁ 1 := ellipseX₁_mem_upperHalfPlane
    simp only [PiLp.sub_apply, hy1, sub_zero, PiLp.zero_apply] at h1
    linarith
  have hv₀ := (optimalVelocity_props isAdmissibleDynamics_ellipseF₀ hne₀ hζ₀).1
  have hv₁ := (optimalVelocity_props isAdmissibleDynamics_ellipseF₁ hne₁ hζ₁).1
  have hsnell : (ζ₀ + ζ₁) (EuclideanSpace.single 0 1) = 0 :=
    (neg_mem_dualNormalCone_xAxisInterface_iff hyI (ζ₀ + ζ₁)).1 (Set.mem_neg.1 hN)
  refine ⟨y, ⟨hy, hyI, (ellipse_minimizer_bracket hy).1, ζ₀, ζ₁, hζ₀, hζ₁, hN, hsnell, hv₀, hv₁⟩,
    fun y' hy' ↦ hyuniq y' hy'.1⟩

end Papers.arxiv_2303_08281
