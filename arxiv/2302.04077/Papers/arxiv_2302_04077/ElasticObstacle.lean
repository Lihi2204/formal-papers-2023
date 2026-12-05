/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04077.SublinearConvergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2302_04077.LinearConvergence
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Discretized Minimal-Surface Elastic Obstacle Problem and MGProx Convergence

This module formalizes Section 5 (`5exp.tex`) of Ang, De Sterck, and Vavasis (`arXiv:2302.04077`),
establishing the convex-analytic, spectral, subdifferential, proximal, and two-level `MGProx`
convergence theory of the discretized 2D minimal-surface Elastic Obstacle Problem (`EOP-1`):

1. **Minimal-surface area density** (`eopAreaDensity`, `eopAreaGrad`):
   Fréchet gradient, global $1$-smoothness, convexity, strict convexity, linear coercivity, local
   strong convexity on `Metric.closedBall 0 R` with modulus $((1 + R^2)\sqrt{1 + R^2})^{-1}$, and
   failure of global strong convexity on `Set.univ`.
2. **2D Dirichlet finite-difference stencils** (`eopDiffX`, `eopDiffY`,
   `eopStencil`): trivial kernels for $h \neq 0$, discrete Poincaré coercivity, sharp
   stencil bound $\|F_p z\|^2 \le (3 / h^2) \|z\|^2$ (`‖eopStencil N h p‖ ≤ √3 / h`), and global
   energy bound $\sum_p \|F_p z\|^2 \le (8 / h^2) \|z\|^2$.
3. **Discretized objective, repaired smoothness, and Erratum 5 counterexample**
   (`eopSmoothObj`, `eopSmoothGrad`): stencil and `D^* + E^*` gradients,
   repaired smoothness constants $3 N^2 / h^2$ and $8 / h^2$, counterexample
   `eop_erratum_smoothness_constant_counterexample` refuting $\sqrt{3} N^2 / h$ at
   $N = 1, h = 1 / 2$, bounded strong convexity vs. global failure, and linear coercivity.
4. **Max-penalty subdifferential, proximal operator, and unique minimizer**
   (`eopMaxPenaltyCoord`, `eopMaxPenaltyObj`): exact piecewise 1D/grid
   subdifferentials, Moreau–Yosida resolvent (`prox`) formulas, and unique global minimizer.
5. **2D full-weighting restriction and end-to-end `MGProx` convergence**
   (`eopFullWeighting2D`, `compositeObj_mgproxTwoLevelIter_eop_sub_le`,
   `eop_mgprox_witness`): $(1/8)[1,2,1]^\top \otimes [1,2,1]$ restriction, coercive
   sublevel boundedness, $\mathcal{O}(1 / (k + 1))$ convergence, and an `M = 1` witness.

## Main declarations

* `eopAreaDensity`, `eopAreaGrad`,
  `hasLipschitzGrad_eopAreaDensity`, `strictConvexOn_eopAreaDensity`,
  `strongConvexOn_closedBall_eopAreaDensity`,
  `not_exists_strongConvexOn_univ_eopAreaDensity`.
* `eopDiffX`, `eopDiffY`, `eopStencil`,
  `ker_eopDiffX_eq_bot`, `ker_eopDiffY_eq_bot`,
  `norm_eopStencil_sq_le`, `norm_eopStencil_le`,
  `sum_norm_eopStencil_sq_le`.
* `eopSmoothObj`, `eopSmoothGrad`,
  `eopSmoothGrad_eq_adjoint_add`, `hasLipschitzGrad_eopSmoothObj_three`,
  `hasLipschitzGrad_eopSmoothObj_eight`,
  `eop_erratum_smoothness_constant_counterexample`,
  `strongConvexOn_eopSmoothObj_of_isBounded`,
  `not_exists_strongConvexOn_univ_eopSmoothObj`.
* `eopMaxPenaltyCoord`, `eopMaxPenaltyObj`,
  `subdifferential_eopMaxPenaltyCoord`,
  `moreauYosidaResolvent_eopMaxPenaltyCoord`,
  `moreauYosidaResolvent_eopMaxPenaltyCoord_one`,
  `existsUnique_isMinOn_eopComposite`.
* `eopFullWeighting2D`, `eopFullWeighting2D_const`,
  `compositeObj_mgproxTwoLevelIter_eop_sub_le`, `eop_mgprox_witness`.

## Source correspondence

* `5exp.tex` (`\label{def:psi_F}`, lines 114–144, 210–220): Section 1.
* `5exp.tex` (lines 76–95, 118–124, 225–242): Section 2.
* `5exp.tex` (`\label{prob:EOP-1}`, lines 102–248):
  Section 3 and `existsUnique_isMinOn_eopComposite`.
* `5exp.tex` (`\label{eqn:subdiff_prox_maxpen}`, lines 271–303): Sections 4–5.

## Formalization Notes

* **Erratum 5 (`5exp.tex:207, 232–233, 387`)**: Proposition 5.1 writes
  $L_0 = \sqrt{3} N^2 / h$ instead of $3 N^2 / h^2$, forgetting to square
  $\|F_{(i,j),:}\|_2 \le \sqrt{3} / h$ in $\|F^\top F\|_2 = \|F\|_2^2$. Refuted at $N = 1$,
  $h = 1 / 2$ by `eop_erratum_smoothness_constant_counterexample`; repaired by
  `hasLipschitzGrad_eopSmoothObj_three` and
  `hasLipschitzGrad_eopSmoothObj_eight`. Also clarifies bounded vs. global strong
  convexity (`5exp.tex:203, 207`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Minimal-surface area density `ψ(w) = √(1 + ‖w‖ ^ 2)` -/

section AreaDensity

private lemma norm_sq_fin2_eq (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Minimal-surface area density $\psi(w) = \sqrt{1 + \|w\|^2}$ on `EuclideanSpace ℝ (Fin 2)`. -/
def eopAreaDensity (w : EuclideanSpace ℝ (Fin 2)) : ℝ := √(1 + ‖w‖ ^ 2)

/-- Defining formula for `eopAreaDensity`. -/
theorem eopAreaDensity_def (w : EuclideanSpace ℝ (Fin 2)) :
    eopAreaDensity w = √(1 + ‖w‖ ^ 2) := rfl

/-- Coordinate representation `eopAreaDensity w = √(1 + w 0 ^ 2 + w 1 ^ 2)` on `Fin 2`. -/
theorem eopAreaDensity_eq_sqrt_coords (w : EuclideanSpace ℝ (Fin 2)) :
    eopAreaDensity w = √(1 + w 0 ^ 2 + w 1 ^ 2) := by
  rw [eopAreaDensity_def, norm_sq_fin2_eq, ← add_assoc]

@[simp, grind =]
theorem eopAreaDensity_zero : eopAreaDensity 0 = 1 := by simp [eopAreaDensity_def]

/-- Lower bound `1 ≤ eopAreaDensity w` for all `w`. -/
theorem one_le_eopAreaDensity (w : EuclideanSpace ℝ (Fin 2)) : 1 ≤ eopAreaDensity w :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w‖]))

/-- Linear coercivity `‖w‖ ≤ eopAreaDensity w` for all `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_le_eopAreaDensity (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ≤ eopAreaDensity w :=
  (Real.sqrt_sq (norm_nonneg w)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Linear upper bound `eopAreaDensity w ≤ 1 + ‖w‖` for all `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem eopAreaDensity_le_one_add_norm (w : EuclideanSpace ℝ (Fin 2)) :
    eopAreaDensity w ≤ 1 + ‖w‖ :=
  (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])).trans_eq (Real.sqrt_sq (by positivity))

/-- Closed-form Euclidean gradient `(√(1 + ‖w‖ ^ 2))⁻¹ • w` of `eopAreaDensity`. -/
def eopAreaGrad (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (√(1 + ‖w‖ ^ 2))⁻¹ • w

/-- Defining formula for `eopAreaGrad`. -/
theorem eopAreaGrad_def (w : EuclideanSpace ℝ (Fin 2)) :
    eopAreaGrad w = (√(1 + ‖w‖ ^ 2))⁻¹ • w := rfl

@[simp, grind =]
theorem eopAreaGrad_apply (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    eopAreaGrad w i = (√(1 + ‖w‖ ^ 2))⁻¹ * w i := rfl

/-- Coordinate formula `eopAreaGrad w i = w i / √(1 + w 0 ^ 2 + w 1 ^ 2)` on `Fin 2`. -/
theorem eopAreaGrad_apply_coords (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    eopAreaGrad w i = w i / √(1 + w 0 ^ 2 + w 1 ^ 2) := by
  rw [eopAreaGrad_apply, norm_sq_fin2_eq, ← add_assoc, inv_mul_eq_div]

@[simp, grind =]
theorem eopAreaGrad_zero : eopAreaGrad 0 = 0 := by simp [eopAreaGrad_def]

/-- Exact Fréchet derivative of `eopAreaDensity` at `w`. -/
theorem hasFDerivAt_eopAreaDensity (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt eopAreaDensity (innerSL ℝ (eopAreaGrad w)) w := by
  have hq_pos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt w
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add 1)).congr_fderiv ?_
  ext v; have : √(1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq_pos).ne'
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply, eopAreaGrad_def,
    inner_smul_left, RCLike.conj_to_real]; field_simp; norm_num

private lemma hasDerivAt_inner_eopAreaGrad_line (u d z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪eopAreaGrad (u + s • d), z⟫_ℝ)
      ((⟪d, z⟫_ℝ * (1 + ‖u + t • d‖ ^ 2) - ⟪u + t • d, d⟫_ℝ * ⟪u + t • d, z⟫_ℝ) /
        ((1 + ‖u + t • d‖ ^ 2) * √(1 + ‖u + t • d‖ ^ 2))) t := by
  have hq_pos : 0 < 1 + ‖u + t • d‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + ‖u + t • d‖ ^ 2) := Real.sqrt_pos.2 hq_pos
  have hnum : HasDerivAt (fun s : ℝ ↦ ⟪u + s • d, z⟫_ℝ) ⟪d, z⟫_ℝ t := by
    rw [show (fun s : ℝ ↦ ⟪u + s • d, z⟫_ℝ) = fun s ↦ ⟪u, z⟫_ℝ + s * ⟪d, z⟫_ℝ by
      ext s; rw [inner_add_left, real_inner_smul_left]]
    exact (((hasDerivAt_id' t).mul_const ⟪d, z⟫_ℝ).const_add ⟪u, z⟫_ℝ).congr_deriv (one_mul _)
  have hq : HasDerivAt (fun s : ℝ ↦ 1 + ‖u + s • d‖ ^ 2) (2 * ⟪u + t • d, d⟫_ℝ) t := by
    rw [show (fun s : ℝ ↦ 1 + ‖u + s • d‖ ^ 2) =
        fun s ↦ (1 + ‖u‖ ^ 2) + s * (2 * ⟪u, d⟫_ℝ) + s ^ 2 * ‖d‖ ^ 2 by
      ext s
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring]
    refine ((((hasDerivAt_id' t).mul_const (2 * ⟪u, d⟫_ℝ)).const_add (1 + ‖u‖ ^ 2)).add
      ((hasDerivAt_pow 2 t).mul_const (‖d‖ ^ 2))).congr_deriv ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hden : HasDerivAt (fun s : ℝ ↦ √(1 + ‖u + s • d‖ ^ 2))
      (⟪u + t • d, d⟫_ℝ / √(1 + ‖u + t • d‖ ^ 2)) t := by
    refine ((Real.hasDerivAt_sqrt hq_pos.ne').comp t hq).congr_deriv ?_
    have : √(1 + ‖u + t • d‖ ^ 2) ≠ 0 := hsqrt_pos.ne'; field_simp
  rw [show (fun s : ℝ ↦ ⟪eopAreaGrad (u + s • d), z⟫_ℝ) =
      fun s ↦ ⟪u + s • d, z⟫_ℝ / √(1 + ‖u + s • d‖ ^ 2) by
    ext s; rw [eopAreaGrad_def, real_inner_smul_left, inv_mul_eq_div]]
  refine (hnum.div hden hsqrt_pos.ne').congr_deriv ?_
  have hsq := Real.sq_sqrt hq_pos.le
  have : √(1 + ‖u + t • d‖ ^ 2) ≠ 0 := hsqrt_pos.ne'
  have : 1 + ‖u + t • d‖ ^ 2 ≠ 0 := hq_pos.ne'
  field_simp; rw [hsq]

private lemma hessian_quad_fin2_eq (w d : EuclideanSpace ℝ (Fin 2)) :
    ⟪d, d⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, d⟫_ℝ =
      ‖d‖ ^ 2 + (w 0 * d 1 - w 1 * d 0) ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_sq_fin2_eq d, norm_sq_fin2_eq w, inner_fin2_eq]; ring

private lemma hessian_bilinear_fin2_le (w d z : EuclideanSpace ℝ (Fin 2)) :
    ⟪d, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, z⟫_ℝ ≤ ‖d‖ * ‖z‖ * (1 + ‖w‖ ^ 2) := by
  have hcs : (⟪d, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, z⟫_ℝ) ^ 2 ≤
      (⟪d, d⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, d⟫_ℝ) *
        (⟪z, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, z⟫_ℝ * ⟪w, z⟫_ℝ) := by
    have hdiff : (⟪d, d⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, d⟫_ℝ) *
        (⟪z, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, z⟫_ℝ * ⟪w, z⟫_ℝ) -
        (⟪d, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, z⟫_ℝ) ^ 2 =
        (d 0 * z 1 - d 1 * z 0) ^ 2 +
          (d 0 * (w 0 * z 1 - w 1 * z 0) - z 0 * (w 0 * d 1 - w 1 * d 0)) ^ 2 +
          (d 1 * (w 0 * z 1 - w 1 * z 0) - z 1 * (w 0 * d 1 - w 1 * d 0)) ^ 2 := by
      simp only [norm_sq_fin2_eq, inner_fin2_eq]; ring
    linarith [hdiff, sq_nonneg (d 0 * z 1 - d 1 * z 0),
      sq_nonneg (d 0 * (w 0 * z 1 - w 1 * z 0) - z 0 * (w 0 * d 1 - w 1 * d 0)),
      sq_nonneg (d 1 * (w 0 * z 1 - w 1 * z 0) - z 1 * (w 0 * d 1 - w 1 * d 0))]
  have hdd : ⟪d, d⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, d⟫_ℝ ≤ ‖d‖ ^ 2 * (1 + ‖w‖ ^ 2) := by
    rw [real_inner_self_eq_norm_sq]; linarith [sq_nonneg ⟪w, d⟫_ℝ]
  have hzz : ⟪z, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, z⟫_ℝ * ⟪w, z⟫_ℝ ≤ ‖z‖ ^ 2 * (1 + ‖w‖ ^ 2) := by
    rw [real_inner_self_eq_norm_sq]; linarith [sq_nonneg ⟪w, z⟫_ℝ]
  have hzz0 : 0 ≤ ⟪z, z⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, z⟫_ℝ * ⟪w, z⟫_ℝ := by
    rw [hessian_quad_fin2_eq]; positivity
  have hprod := (hcs.trans (mul_le_mul hdd hzz hzz0 (by positivity))).trans_eq
    (by ring : (‖d‖ ^ 2 * (1 + ‖w‖ ^ 2)) * (‖z‖ ^ 2 * (1 + ‖w‖ ^ 2)) =
      (‖d‖ * ‖z‖ * (1 + ‖w‖ ^ 2)) ^ 2)
  exact (le_abs_self _).trans ((sq_le_sq.1 hprod).trans_eq (abs_of_nonneg (by positivity)))

/-- Global `1`-smoothness (`TauCeti.HasLipschitzGrad 1`) of `eopAreaDensity`. -/
theorem hasLipschitzGrad_eopAreaDensity :
    TauCeti.HasLipschitzGrad 1 eopAreaDensity eopAreaGrad := by
  refine ⟨zero_le_one, hasFDerivAt_eopAreaDensity, fun x y ↦ ?_⟩
  rw [one_mul]; set d := x - y; set z := eopAreaGrad x - eopAreaGrad y
  let φ : ℝ → ℝ := fun s ↦ ⟪eopAreaGrad (y + s • d), z⟫_ℝ
  have hderiv := hasDerivAt_inner_eopAreaGrad_line y d z
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (continuous_iff_continuousAt.2 fun s ↦ (hderiv s).continuousAt).continuousOn
    (fun s _ ↦ hderiv s)
  rw [show (φ 1 - φ 0) / (1 - 0) = ‖z‖ ^ 2 by simp [sub_zero, div_one, φ, d, ← inner_sub_left, z]]
    at hξ
  set w := y + ξ • d
  have hq_pos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hbound : ‖z‖ ^ 2 ≤ ‖d‖ * ‖z‖ := by
    rw [← hξ]
    refine (div_le_div_of_nonneg_right (hessian_bilinear_fin2_le w d z) (by positivity)).trans ?_
    have : 1 + ‖w‖ ^ 2 ≠ 0 := hq_pos.ne'
    rw [show (‖d‖ * ‖z‖ * (1 + ‖w‖ ^ 2)) / ((1 + ‖w‖ ^ 2) * √(1 + ‖w‖ ^ 2)) =
      ‖d‖ * ‖z‖ / √(1 + ‖w‖ ^ 2) by field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one
      (one_le_eopAreaDensity w)).trans_eq (div_one _)
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0]; exact norm_nonneg d
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hbound)
      (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0))

/-- Explicit local strong convexity of `eopAreaDensity` on `Metric.closedBall 0 R`
with modulus `1 / ((1 + R ^ 2) * √(1 + R ^ 2))` for every radius `R : ℝ`. -/
theorem strongConvexOn_closedBall_eopAreaDensity (R : ℝ) :
    StrongConvexOn (Metric.closedBall 0 R) (1 / ((1 + R ^ 2) * √(1 + R ^ 2))) eopAreaDensity := by
  rw [strongConvexOn_iff_convex]
  let μ : ℝ := 1 / ((1 + R ^ 2) * √(1 + R ^ 2))
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ eopAreaDensity w - μ / 2 * ‖w‖ ^ 2
  have hsupp : ∀ z ∈ closedBall 0 R, ∀ x ∈ closedBall 0 R,
      ψ z + ⟪eopAreaGrad z - μ • z, x - z⟫_ℝ ≤ ψ x := by
    intro z hz x hx; set d := x - z
    let f₁ : ℝ → ℝ := ψ ∘ fun t : ℝ ↦ z + t • d
    have hf₁ : ∀ t : ℝ, HasDerivAt f₁ ⟪eopAreaGrad (z + t • d) - μ • (z + t • d), d⟫_ℝ t := by
      intro t
      have hψd : HasFDerivAt ψ (innerSL ℝ (eopAreaGrad (z + t • d) - μ • (z + t • d)))
          (z + t • d) := by
        refine ((hasFDerivAt_eopAreaDensity _).sub
          (((hasStrictFDerivAt_norm_sq _).hasFDerivAt).const_mul (μ / 2))).congr_fderiv ?_
        ext v; simp only [sub_apply, innerSL_apply_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
          inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
      have hline : HasDerivAt (fun r : ℝ ↦ z + r • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add z
      exact hψd.comp_hasDerivAt t hline
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope f₁ _ zero_lt_one
      (continuous_iff_continuousAt.2 fun t ↦ (hf₁ t).continuousAt).continuousOn (fun t _ ↦ hf₁ t)
    rw [show (f₁ 1 - f₁ 0) / (1 - 0) = ψ x - ψ z by simp [f₁, d]] at hξ
    let f₂ : ℝ → ℝ := fun s ↦ ⟪eopAreaGrad (z + s • d), d⟫_ℝ
    have hf₂ := hasDerivAt_inner_eopAreaGrad_line z d d
    obtain ⟨η, hη_mem, hη⟩ := exists_hasDerivAt_eq_slope f₂ _ hξ_mem.1
      (continuous_iff_continuousAt.2 fun s ↦ (hf₂ s).continuousAt).continuousOn (fun s _ ↦ hf₂ s)
    set w := z + η • d
    have hw_ball : w ∈ closedBall 0 R := by
      rw [show w = (1 - η) • z + η • x by dsimp [w, d]; module]
      exact (convex_closedBall 0 R) hz hx (by linarith [hη_mem.2, hξ_mem.2]) hη_mem.1.le (by ring)
    have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw_ball) 2
    have hden_le : (1 + ‖w‖ ^ 2) * √(1 + ‖w‖ ^ 2) ≤ (1 + R ^ 2) * √(1 + R ^ 2) :=
      mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (by positivity) (by positivity)
    have hnum_ge : ‖d‖ ^ 2 ≤ ⟪d, d⟫_ℝ * (1 + ‖w‖ ^ 2) - ⟪w, d⟫_ℝ * ⟪w, d⟫_ℝ := by
      rw [hessian_quad_fin2_eq]; linarith [sq_nonneg (w 0 * d 1 - w 1 * d 0)]
    have hf₂_ge : μ * ‖d‖ ^ 2 ≤ (f₂ ξ - f₂ 0) / (ξ - 0) := by
      rw [← hη]
      exact ((show μ * ‖d‖ ^ 2 = ‖d‖ ^ 2 / ((1 + R ^ 2) * √(1 + R ^ 2)) from
        one_div_mul_eq_div _ _).trans_le (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          hden_le)).trans (div_le_div_of_nonneg_right hnum_ge (by positivity))
    have hmul_ξ := (le_div_iff₀ (sub_pos.2 hξ_mem.1)).1 hf₂_ge
    simp only [sub_zero, f₂, zero_smul, add_zero] at hmul_ξ
    have hlin : ⟪eopAreaGrad (z + ξ • d) - μ • (z + ξ • d), d⟫_ℝ =
        ⟪eopAreaGrad (z + ξ • d), d⟫_ℝ - μ * ⟪z, d⟫_ℝ - μ * ‖d‖ ^ 2 * ξ := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have hlin0 : ⟪eopAreaGrad z - μ • z, d⟫_ℝ = ⟪eopAreaGrad z, d⟫_ℝ - μ * ⟪z, d⟫_ℝ := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    linarith
  refine ⟨convex_closedBall 0 R, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ closedBall 0 R := (convex_closedBall 0 R) hx hy ha hb hab
  have hx_le := mul_le_mul_of_nonneg_left (hsupp z hz x hx) ha
  have hy_le := mul_le_mul_of_nonneg_left (hsupp z hz y hy) hb
  have hcancel : a * ⟪eopAreaGrad z - μ • z, x - z⟫_ℝ +
      b * ⟪eopAreaGrad z - μ • z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - z) + b • (y - z) = (a * (1 - (a + b))) • x +
        (b * (1 - (a + b))) • y by dsimp [z]; module, hab]; simp
  have hab_ψ : a * ψ z + b * ψ z = ψ z := by rw [← add_mul, hab, one_mul]
  change ψ z ≤ a * ψ x + b * ψ y; linarith

/-- Global convexity of `eopAreaDensity` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_eopAreaDensity : ConvexOn ℝ univ eopAreaDensity :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦
    ((strongConvexOn_closedBall_eopAreaDensity (max ‖x‖ ‖y‖)).convexOn fun _ ↦ by positivity).2
      (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _))
      ha hb hab⟩

/-- Strict global convexity of `eopAreaDensity` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strictConvexOn_eopAreaDensity : StrictConvexOn ℝ univ eopAreaDensity :=
  ⟨convex_univ, fun x _ y _ hxy _ _ ha hb hab ↦
    ((strongConvexOn_closedBall_eopAreaDensity (max ‖x‖ ‖y‖)).strictConvexOn
      (div_pos zero_lt_one (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))))).2
      (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _))
      hxy ha hb hab⟩

/-- Failure of global strong convexity for `eopAreaDensity` on `Set.univ`. -/
theorem not_exists_strongConvexOn_univ_eopAreaDensity :
    ¬ ∃ μ > 0, StrongConvexOn univ μ eopAreaDensity := by
  rintro ⟨μ, hμ, hsc⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / μ + 1, 0]
  have hv_pos : 0 < 2 / μ + 1 := by positivity
  have hv_norm : ‖v‖ = 2 / μ + 1 := by
    rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_fin2_eq]
    change √((2 / μ + 1) ^ 2 + (0 : ℝ) ^ 2) = 2 / μ + 1
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hv_pos.le]
  have hlow := hsc.add_inner_add_half_le_of_hasFDerivAt (hasFDerivAt_eopAreaDensity 0) v
  simp only [eopAreaDensity_zero, eopAreaGrad_zero, inner_zero_left, add_zero, sub_zero] at hlow
  have hupp := eopAreaDensity_le_one_add_norm v
  rw [hv_norm] at hlow hupp
  have hmul : μ * (2 / μ + 1) = 2 + μ := by have : μ ≠ 0 := hμ.ne'; field_simp
  nlinarith

end AreaDensity

/-! ### 2. 2D Dirichlet finite-difference stencils `D, E` and spectral bounds -/

section FiniteDifferenceStencils

/-- First-order finite-difference operator `D` in the first grid coordinate on `0`-indexed
interior grid `Fin N × Fin N` with homogeneous Dirichlet boundary condition and mesh step `h`. -/
def eopDiffX (N : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun p ↦
        (if p.1.1 = 0 then z p else z p - z (⟨p.1.1 - 1, by omega⟩, p.2)) / h
      map_add' := fun x y ↦ by ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext p; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }

/-- Defining formula for `eopDiffX`. -/
theorem eopDiffX_def (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopDiffX N h z = WithLp.toLp 2 fun p ↦
      (if p.1.1 = 0 then z p else z p - z (⟨p.1.1 - 1, by omega⟩, p.2)) / h := rfl

@[simp, grind =]
theorem eopDiffX_apply (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N))
    (p : Fin N × Fin N) :
    eopDiffX N h z p =
      (if p.1.1 = 0 then z p else z p - z (⟨p.1.1 - 1, by omega⟩, p.2)) / h := rfl

/-- First-order finite-difference operator `E` in the second grid coordinate on `0`-indexed
interior grid `Fin N × Fin N` with homogeneous Dirichlet boundary condition and mesh step `h`. -/
def eopDiffY (N : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun p ↦
        (if p.2.1 = 0 then z p else z p - z (p.1, ⟨p.2.1 - 1, by omega⟩)) / h
      map_add' := fun x y ↦ by ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext p; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }

/-- Defining formula for `eopDiffY`. -/
theorem eopDiffY_def (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopDiffY N h z = WithLp.toLp 2 fun p ↦
      (if p.2.1 = 0 then z p else z p - z (p.1, ⟨p.2.1 - 1, by omega⟩)) / h := rfl

@[simp, grind =]
theorem eopDiffY_apply (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N))
    (p : Fin N × Fin N) :
    eopDiffY N h z p =
      (if p.2.1 = 0 then z p else z p - z (p.1, ⟨p.2.1 - 1, by omega⟩)) / h := rfl

/-- Local 2-vector discrete gradient stencil `z ↦ ![(eopDiffX N h z) p, (eopDiffY N h z) p]`. -/
def eopStencil (N : ℕ) (h : ℝ) (p : Fin N × Fin N) :
    EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ![eopDiffX N h z p, eopDiffY N h z p]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [map_smul] }

/-- Defining formula for `eopStencil`. -/
theorem eopStencil_def (N : ℕ) (h : ℝ) (p : Fin N × Fin N)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopStencil N h p z = WithLp.toLp 2 ![eopDiffX N h z p, eopDiffY N h z p] := rfl

@[simp, grind =]
theorem eopStencil_apply_zero (N : ℕ) (h : ℝ) (p : Fin N × Fin N)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopStencil N h p z 0 = eopDiffX N h z p := rfl

@[simp, grind =]
theorem eopStencil_apply_one (N : ℕ) (h : ℝ) (p : Fin N × Fin N)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopStencil N h p z 1 = eopDiffY N h z p := rfl

private lemma norm_eopStencil_sq_eq (N : ℕ) (h : ℝ) (p : Fin N × Fin N)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    ‖eopStencil N h p z‖ ^ 2 = (eopDiffX N h z p) ^ 2 + (eopDiffY N h z p) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, eopStencil_apply_zero,
    eopStencil_apply_one]

private def swapGrid (N : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  { toFun := fun w ↦ WithLp.toLp 2 fun p ↦ w (p.2, p.1)
    map_add' := fun x y ↦ by ext p; simp
    map_smul' := fun r x ↦ by ext p; simp }

private lemma swapGrid_involutive {N : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    swapGrid N (swapGrid N z) = z := by ext ⟨i, j⟩; rfl

private lemma norm_swapGrid_sq {N : ℕ} (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    ‖swapGrid N z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm]; rfl

private lemma eopDiffY_eq_swapGrid {N : ℕ} (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopDiffY N h z = swapGrid N (eopDiffX N h (swapGrid N z)) := by
  ext ⟨i, j⟩; simp [swapGrid, eopDiffY_apply, eopDiffX_apply]

/-- Trivial kernel of `eopDiffX N h` for any nonzero mesh step `h ≠ 0`. -/
theorem ker_eopDiffX_eq_bot {N : ℕ} {h : ℝ} (hh : h ≠ 0) :
    LinearMap.ker (eopDiffX N h).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro z hz
  have hz' : eopDiffX N h z = 0 := hz
  have hind : ∀ (k : ℕ) (hk : k < N) (j : Fin N), z (⟨k, hk⟩, j) = 0 := by
    intro k; induction k with
    | zero =>
      intro hk j; have h0 : eopDiffX N h z (⟨0, hk⟩, j) = 0 := by rw [hz']; rfl
      simp only [eopDiffX_apply, ↓reduceIte, div_eq_zero_iff] at h0; exact h0.resolve_right hh
    | succ k ih =>
      intro hk j; have h0 : eopDiffX N h z (⟨k + 1, hk⟩, j) = 0 := by rw [hz']; rfl
      simp only [eopDiffX_apply, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        div_eq_zero_iff] at h0
      have hsub := h0.resolve_right hh; rwa [ih (Nat.lt_of_succ_lt hk) j, sub_zero] at hsub
  ext ⟨i, j⟩; exact hind i.1 i.2 j

/-- Trivial kernel of `eopDiffY N h` for any nonzero mesh step `h ≠ 0`. -/
theorem ker_eopDiffY_eq_bot {N : ℕ} {h : ℝ} (hh : h ≠ 0) :
    LinearMap.ker (eopDiffY N h).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro z hz
  have hz' : swapGrid N (eopDiffX N h (swapGrid N z)) = 0 := eopDiffY_eq_swapGrid h z ▸ hz
  have hx0 : eopDiffX N h (swapGrid N z) = 0 := by
    rw [← swapGrid_involutive (eopDiffX N h (swapGrid N z)), hz', map_zero]
  have hsz0 : swapGrid N z = 0 :=
    LinearMap.ker_eq_bot.1 (ker_eopDiffX_eq_bot hh) (hx0.trans (map_zero _).symm)
  rw [← swapGrid_involutive z, hsz0, map_zero]

private lemma coord_eq_mul_sum_eopDiffX {N : ℕ} {h : ℝ} (hh : h ≠ 0)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) (k : ℕ) (hk : k < N) (j : Fin N) :
    z (⟨k, hk⟩, j) = h * ∑ m ∈ Finset.range (k + 1),
      if hm : m < N then eopDiffX N h z (⟨m, hm⟩, j) else 0 := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, hk, ↓reduceDIte, eopDiffX_apply,
      ↓reduceIte]; field_simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih (Nat.lt_of_succ_lt hk)]
    simp only [hk, ↓reduceDIte, eopDiffX_apply, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]; field_simp; ring

/-- Positive coercive lower bound `c * ‖z‖ ^ 2 ≤ ∑ p, ‖eopStencil N h p z‖ ^ 2` for `0 < h`. -/
theorem exists_pos_mul_norm_sq_le_sum_norm_eopStencil_sq {N : ℕ} {h : ℝ} (hh : 0 < h) :
    ∃ c > 0, ∀ z : EuclideanSpace ℝ (Fin N × Fin N),
      c * ‖z‖ ^ 2 ≤ ∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 := by
  refine ⟨1 / (((N : ℝ) ^ 2 + 1) * h ^ 2), by positivity, fun z ↦ ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have hrow : ∀ (i j : Fin N), (z (i, j)) ^ 2 ≤
      (N : ℝ) * h ^ 2 * ∑ m : Fin N, (eopDiffX N h z (m, j)) ^ 2 := by
    intro i j; rw [coord_eq_mul_sum_eopDiffX hh.ne' z i.1 i.2 j, mul_pow]
    let f : ℕ → ℝ := fun m ↦ if hm : m < N then eopDiffX N h z (⟨m, hm⟩, j) else 0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (i.1 + 1)) (fun _ ↦ (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have hsub : ∑ m ∈ Finset.range (i.1 + 1), (f m) ^ 2 ≤
        ∑ m : Fin N, (eopDiffX N h z (m, j)) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.2)
        (fun _ _ _ ↦ sq_nonneg _)).trans_eq
        (Fin.sum_univ_eq_sum_range (fun m ↦ (f m) ^ 2) N ▸
          (Finset.sum_congr rfl fun m _ ↦ by simp [f, m.2]).symm)
    have hmul := mul_le_mul (by exact_mod_cast i.2 : ((i.1 + 1 : ℕ) : ℝ) ≤ N) hsub
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
    exact (mul_le_mul_of_nonneg_left (hcs.trans hmul) (sq_nonneg h)).trans_eq (by ring)
  have hpoinc : ‖z‖ ^ 2 ≤ (N : ℝ) ^ 2 * h ^ 2 * ∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    calc
      ∑ i : Fin N, ∑ j : Fin N, (z (i, j)) ^ 2
          ≤ ∑ _i : Fin N, ∑ j : Fin N,
              ((N : ℝ) * h ^ 2 * ∑ m : Fin N, (eopDiffX N h z (m, j)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
      _ = (N : ℝ) ^ 2 * h ^ 2 * ∑ m : Fin N, ∑ j : Fin N, (eopDiffX N h z (m, j)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_comm]; ring
      _ ≤ (N : ℝ) ^ 2 * h ^ 2 * ∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [norm_eopStencil_sq_eq]; linarith [sq_nonneg (eopDiffY N h z (m, j))]
  nlinarith [show 0 ≤ ∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 from
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

/-- Sharp per-node stencil norm-squared bound `‖eopStencil N h p z‖ ^ 2 ≤ (3 / h ^ 2) * ‖z‖ ^ 2`. -/
theorem norm_eopStencil_sq_le (N : ℕ) (h : ℝ) (p : Fin N × Fin N)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    ‖eopStencil N h p z‖ ^ 2 ≤ (3 / h ^ 2) * ‖z‖ ^ 2 := by
  classical
  rw [norm_eopStencil_sq_eq, eopDiffX_apply, eopDiffY_apply, div_pow, div_pow, ← add_div,
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg h)
  have h1 : (z p) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  have h2 : ∀ {q₁ q₂ : Fin N × Fin N}, q₁ ≠ q₂ → (z q₁) ^ 2 + (z q₂) ^ 2 ≤ ‖z‖ ^ 2 := by
    intro q₁ q₂ hne; rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_pair hne] using Finset.sum_le_univ_sum_of_nonneg
      (s := ({q₁, q₂} : Finset (Fin N × Fin N))) (f := fun q ↦ (z q) ^ 2) (fun _ ↦ sq_nonneg _)
  set q₁ : Fin N × Fin N := (⟨p.1.1 - 1, by omega⟩, p.2)
  set q₂ : Fin N × Fin N := (p.1, ⟨p.2.1 - 1, by omega⟩)
  by_cases hx : p.1.1 = 0 <;> by_cases hy : p.2.1 = 0 <;> simp only [hx, hy, ↓reduceIte]
  · nlinarith [h1]
  · have hpq : p ≠ q₂ := fun e ↦ by have := congrArg (·.2.1) e; dsimp [q₂] at this; omega
    nlinarith [h2 hpq, sq_nonneg (z p + z q₂), sq_nonneg (z q₂)]
  · have hpq : p ≠ q₁ := fun e ↦ by have := congrArg (·.1.1) e; dsimp [q₁] at this; omega
    nlinarith [h2 hpq, sq_nonneg (z p + z q₁), sq_nonneg (z q₁)]
  · have hp1 : p ≠ q₁ := fun e ↦ by have := congrArg (·.1.1) e; dsimp [q₁] at this; omega
    have hp2 : p ≠ q₂ := fun e ↦ by have := congrArg (·.2.1) e; dsimp [q₂] at this; omega
    have h12 : q₁ ≠ q₂ := fun e ↦ by have := congrArg (·.1.1) e; dsimp [q₁, q₂] at this; omega
    have h3 : (z p) ^ 2 + (z q₁) ^ 2 + (z q₂) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := ({p, q₁, q₂} : Finset (Fin N × Fin N)))
        (f := fun q ↦ (z q) ^ 2) (fun _ ↦ sq_nonneg _)
      rwa [Finset.sum_insert (by simp [hp1, hp2]), Finset.sum_pair h12, ← add_assoc] at hsub
    nlinarith [h3, sq_nonneg (z p + z q₁ + z q₂), sq_nonneg (z q₁ - z q₂)]

/-- Operator norm bound `‖eopStencil N h p‖ ≤ √3 / h` for `0 < h`. -/
theorem norm_eopStencil_le {N : ℕ} {h : ℝ} (hh : 0 < h) (p : Fin N × Fin N) :
    ‖eopStencil N h p‖ ≤ √3 / h := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hsq := (norm_eopStencil_sq_le N h p z).trans_eq
    (by rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] :
      (3 / h ^ 2) * ‖z‖ ^ 2 = (√3 / h * ‖z‖) ^ 2)
  exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma norm_eopDiffX_sq_le {N : ℕ} (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    ‖eopDiffX N h z‖ ^ 2 ≤ (4 / h ^ 2) * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let g : Fin N → ℝ := fun i ↦ if i.1 = 0 then 0 else (z (⟨i.1 - 1, by omega⟩, j)) ^ 2
  have hterm : ∀ i : Fin N, (eopDiffX N h z (i, j)) ^ 2 ≤
      (2 / h ^ 2) * (z (i, j)) ^ 2 + (2 / h ^ 2) * g i := by
    intro i; dsimp only [g]; rw [eopDiffX_apply, div_pow]
    split_ifs
    · rw [mul_zero, add_zero, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (z (i, j))]) (sq_nonneg h)
    · rw [← mul_add, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg (z (i, j) + z (⟨i.1 - 1, by omega⟩, j))]) (sq_nonneg h)
  have hshift : ∑ i : Fin N, g i ≤ ∑ k : Fin N, (z (k, j)) ^ 2 := by
    rcases N with _ | m
    · simp
    · rw [Fin.sum_univ_succ]
      simp only [show g 0 = 0 by simp [g], zero_add,
        show ∀ i : Fin m, g i.succ = (z (Fin.castSuccEmb i, j)) ^ 2 from fun _ ↦ rfl]
      exact (Finset.sum_map Finset.univ Fin.castSuccEmb (fun k ↦ (z (k, j)) ^ 2)).symm.trans_le
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  calc
    ∑ i : Fin N, (eopDiffX N h z (i, j)) ^ 2
        ≤ ∑ i : Fin N, ((2 / h ^ 2) * (z (i, j)) ^ 2 + (2 / h ^ 2) * g i) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (2 / h ^ 2) * (∑ i : Fin N, (z (i, j)) ^ 2) + (2 / h ^ 2) * ∑ i : Fin N, g i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 / h ^ 2) * (∑ i : Fin N, (z (i, j)) ^ 2) +
          (2 / h ^ 2) * (∑ i : Fin N, (z (i, j)) ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hshift (by positivity)) _
    _ = 4 / h ^ 2 * ∑ i : Fin N, (z (i, j)) ^ 2 := by ring

/-- Mesh-optimal global discrete Dirichlet energy bound:
`∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 ≤ (8 / h ^ 2) * ‖z‖ ^ 2`. -/
theorem sum_norm_eopStencil_sq_le (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    ∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 ≤ (8 / h ^ 2) * ‖z‖ ^ 2 := by
  have hsplit : ∑ p : Fin N × Fin N, ‖eopStencil N h p z‖ ^ 2 =
      ‖eopDiffX N h z‖ ^ 2 + ‖eopDiffY N h z‖ ^ 2 :=
    (Finset.sum_congr rfl fun p _ ↦ norm_eopStencil_sq_eq N h p z).trans
      (by rw [Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq])
  have hy : ‖eopDiffY N h z‖ ^ 2 ≤ (4 / h ^ 2) * ‖z‖ ^ 2 := by
    rw [eopDiffY_eq_swapGrid, norm_swapGrid_sq]
    exact (norm_eopDiffX_sq_le h (swapGrid N z)).trans_eq (by rw [norm_swapGrid_sq])
  have hsum : (4 / h ^ 2) * ‖z‖ ^ 2 + (4 / h ^ 2) * ‖z‖ ^ 2 = (8 / h ^ 2) * ‖z‖ ^ 2 := by ring
  rw [hsplit]; linarith [norm_eopDiffX_sq_le h z]

end FiniteDifferenceStencils

/-! ### 3. Discretized smooth objective, repaired smoothness, and Erratum 5 counterexample -/

section SmoothObjective

/-- Discretized minimal-surface area functional
`f₀(z) = ∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p z)`. -/
def eopSmoothObj (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) : ℝ :=
  ∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p z)

/-- Defining formula for `eopSmoothObj`. -/
theorem eopSmoothObj_def (N : ℕ) (h : ℝ) :
    eopSmoothObj N h = fun z ↦ ∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p z) := rfl

@[simp, grind =]
theorem eopSmoothObj_apply (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopSmoothObj N h z = ∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p z) := rfl

/-- Value of `eopSmoothObj` at the zero grid vector: `eopSmoothObj N h 0 = N ^ 2`. -/
theorem eopSmoothObj_zero (N : ℕ) (h : ℝ) : eopSmoothObj N h 0 = (N : ℝ) ^ 2 := by
  simp only [eopSmoothObj_apply, map_zero, eopAreaDensity_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]; ring

private lemma card_sq_le_eopSmoothObj (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    (N : ℝ) ^ 2 ≤ eopSmoothObj N h z := by
  rw [← eopSmoothObj_zero N h, eopSmoothObj_apply, eopSmoothObj_apply]
  exact Finset.sum_le_sum fun p _ ↦ by
    simpa only [map_zero, eopAreaDensity_zero] using one_le_eopAreaDensity (eopStencil N h p z)

/-- Closed-form Euclidean gradient of `eopSmoothObj`. -/
def eopSmoothGrad (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    EuclideanSpace ℝ (Fin N × Fin N) :=
  ∑ p : Fin N × Fin N, (eopStencil N h p).adjoint (eopAreaGrad (eopStencil N h p z))

/-- Defining formula for `eopSmoothGrad`. -/
theorem eopSmoothGrad_def (N : ℕ) (h : ℝ) :
    eopSmoothGrad N h = fun z ↦
      ∑ p : Fin N × Fin N, (eopStencil N h p).adjoint (eopAreaGrad (eopStencil N h p z)) := rfl

@[simp, grind =]
theorem eopSmoothGrad_apply (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopSmoothGrad N h z =
      ∑ p : Fin N × Fin N, (eopStencil N h p).adjoint (eopAreaGrad (eopStencil N h p z)) := rfl

/-- The Euclidean gradient `eopSmoothGrad` vanishes at `0`. -/
theorem eopSmoothGrad_zero (N : ℕ) (h : ℝ) : eopSmoothGrad N h 0 = 0 := by
  simp [eopSmoothGrad_apply]

/-- Explicit global matrix-adjoint decomposition of `eopSmoothGrad` via
`(eopDiffX N h).adjoint` and `(eopDiffY N h).adjoint`. -/
theorem eopSmoothGrad_eq_adjoint_add (N : ℕ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopSmoothGrad N h z =
      (eopDiffX N h).adjoint (WithLp.toLp 2 fun p ↦ eopAreaGrad (eopStencil N h p z) 0) +
        (eopDiffY N h).adjoint (WithLp.toLp 2 fun p ↦ eopAreaGrad (eopStencil N h p z) 1) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [eopSmoothGrad_apply, sum_inner, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fin2_eq, eopStencil_apply_zero,
    eopStencil_apply_one]; simp [mul_comm]

/-- Exact Fréchet derivative of `eopSmoothObj` at `z`. -/
theorem hasFDerivAt_eopSmoothObj (N : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N)) :
    HasFDerivAt (eopSmoothObj N h) (innerSL ℝ (eopSmoothGrad N h z)) z := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
    (hasLipschitzGrad_mgproxCoarseObj (eopStencil N h p)
      hasLipschitzGrad_eopAreaDensity).hasFDerivAt z
  rw [show (fun u ↦ ∑ p : Fin N × Fin N, mgproxCoarseObj (eopStencil N h p) eopAreaDensity u) =
      eopSmoothObj N h by ext u; simp [mgproxCoarseObj_apply]] at hsum
  exact hsum.congr_fderiv (by rw [eopSmoothGrad_apply, map_sum])

/-- Global convexity of `eopSmoothObj` on `EuclideanSpace ℝ (Fin N × Fin N)`. -/
theorem convexOn_eopSmoothObj (N : ℕ) (h : ℝ) : ConvexOn ℝ univ (eopSmoothObj N h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [eopSmoothObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by
    simpa only [map_add, map_smul, smul_eq_mul] using
      convexOn_eopAreaDensity.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Strict global convexity of `eopSmoothObj` for any nonzero mesh step `h ≠ 0`. -/
theorem strictConvexOn_eopSmoothObj {N : ℕ} {h : ℝ} (hh : h ≠ 0) :
    StrictConvexOn ℝ univ (eopSmoothObj N h) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff_ne : eopDiffX N h x ≠ eopDiffX N h y := fun heq ↦
    hxy (LinearMap.ker_eq_bot.1 (ker_eopDiffX_eq_bot hh) heq)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin N × Fin N, eopDiffX N h x p₀ ≠ eopDiffX N h y p₀ := by
    by_contra! hall; exact hdiff_ne (by ext p; exact hall p)
  have hst_ne : eopStencil N h p₀ x ≠ eopStencil N h p₀ y := fun heq ↦
    hp₀ (by simpa only [eopStencil_apply_zero] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
  simp only [eopSmoothObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · simpa only [map_add, map_smul, smul_eq_mul] using
      convexOn_eopAreaDensity.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  · simpa only [map_add, map_smul, smul_eq_mul] using
      strictConvexOn_eopAreaDensity.2 (mem_univ _) (mem_univ _) hst_ne ha hb hab

/-- Repaired triangle-inequality smoothness bound (`3 * N ^ 2 / h ^ 2`) for
`eopSmoothObj` when `0 < h`. -/
theorem hasLipschitzGrad_eopSmoothObj_three {N : ℕ} {h : ℝ} (hh : 0 < h) :
    TauCeti.HasLipschitzGrad (3 * (N : ℝ) ^ 2 / h ^ 2) (eopSmoothObj N h) (eopSmoothGrad N h) := by
  refine ⟨by positivity, hasFDerivAt_eopSmoothObj N h, fun x y ↦ ?_⟩
  rw [eopSmoothGrad_apply, eopSmoothGrad_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (3 / h ^ 2) * ‖x - y‖)
    fun p _ ↦ ?_).trans_eq ?_)
  · have hp_lip := (hasLipschitzGrad_mgproxCoarseObj (eopStencil N h p)
      hasLipschitzGrad_eopAreaDensity).lipschitz x y
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_eopStencil_le hh p) 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hle
    exact hp_lip.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]; ring

/-- Mesh-optimal global smoothness bound (`8 / h ^ 2`) for `eopSmoothObj` when
`0 < h`. -/
theorem hasLipschitzGrad_eopSmoothObj_eight {N : ℕ} {h : ℝ} (hh : 0 < h) :
    TauCeti.HasLipschitzGrad (8 / h ^ 2) (eopSmoothObj N h) (eopSmoothGrad N h) := by
  refine ⟨by positivity, hasFDerivAt_eopSmoothObj N h, fun x y ↦ ?_⟩
  set gdiff := eopSmoothGrad N h x - eopSmoothGrad N h y
  have hinner : ‖gdiff‖ ^ 2 ≤ (8 / h ^ 2) * ‖x - y‖ * ‖gdiff‖ := by
    rw [← real_inner_self_eq_norm_sq, show ⟪gdiff, gdiff⟫_ℝ = ∑ p : Fin N × Fin N,
        ⟪eopAreaGrad (eopStencil N h p x) - eopAreaGrad (eopStencil N h p y),
          eopStencil N h p gdiff⟫_ℝ by
      dsimp only [gdiff]
      rw [eopSmoothGrad_apply, eopSmoothGrad_apply, ← Finset.sum_sub_distrib, sum_inner]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← map_sub, ContinuousLinearMap.adjoint_inner_left]]
    have hterm : ∑ p : Fin N × Fin N,
        ⟪eopAreaGrad (eopStencil N h p x) - eopAreaGrad (eopStencil N h p y),
          eopStencil N h p gdiff⟫_ℝ ≤
        ∑ p : Fin N × Fin N, ‖eopStencil N h p (x - y)‖ * ‖eopStencil N h p gdiff‖ := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hlip := hasLipschitzGrad_eopAreaDensity.lipschitz
        (eopStencil N h p x) (eopStencil N h p y)
      rw [one_mul, ← map_sub] at hlip
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
    have hsq_prod := ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p ↦ ‖eopStencil N h p (x - y)‖) (fun p ↦ ‖eopStencil N h p gdiff‖)).trans (mul_le_mul
        (sum_norm_eopStencil_sq_le N h (x - y)) (sum_norm_eopStencil_sq_le N h gdiff)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))).trans_eq
        (by ring : ((8 / h ^ 2) * ‖x - y‖ ^ 2) * ((8 / h ^ 2) * ‖gdiff‖ ^ 2) =
          ((8 / h ^ 2) * ‖x - y‖ * ‖gdiff‖) ^ 2)
    have hrhs : 0 ≤ (8 / h ^ 2) * ‖x - y‖ * ‖gdiff‖ :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_pos_of_pos hh).le) (norm_nonneg _))
        (norm_nonneg _)
    exact hterm.trans ((le_abs_self _).trans ((sq_le_sq.1 hsq_prod).trans_eq (abs_of_nonneg hrhs)))
  by_cases hg0 : ‖gdiff‖ = 0
  · rw [hg0]; positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hinner)
      (lt_of_le_of_ne (norm_nonneg gdiff) (Ne.symm hg0))

/-- Compiling counterexample at `N = 1`, `h = 1 / 2` refuting the un-squared smoothness constant
`√3 * N ^ 2 / h` in favor of `3 * N ^ 2 / h ^ 2` (`8 / h ^ 2`). -/
theorem eop_erratum_smoothness_constant_counterexample :
    ¬ TauCeti.HasLipschitzGrad (√3 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ))
      (eopSmoothObj 1 (1 / 2)) (eopSmoothGrad 1 (1 / 2)) := by
  intro hLip
  let p₀ : Fin 1 × Fin 1 := (0, 0)
  let z : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 fun _ ↦ (2 / 7 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {p₀} := by
    ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [p₀]
  have hz_norm : ‖z - 0‖ = 2 / 7 := by
    rw [← Real.sqrt_sq (norm_nonneg _), sub_zero, EuclideanSpace.real_norm_sq_eq, huniv,
      Finset.sum_singleton]; exact Real.sqrt_sq (by norm_num)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, huniv, Finset.sum_singleton]
    exact Real.sqrt_sq (by norm_num)
  have hst_z0 : eopStencil 1 (1 / 2) p₀ z 0 = 4 / 7 := by simp [p₀, z]; norm_num
  have hst_z1 : eopStencil 1 (1 / 2) p₀ z 1 = 4 / 7 := by simp [p₀, z]; norm_num
  have hst_e0 : eopStencil 1 (1 / 2) p₀ e₀ 0 = 2 := by simp [p₀, e₀]
  have hst_e1 : eopStencil 1 (1 / 2) p₀ e₀ 1 = 2 := by simp [p₀, e₀]
  have hsqrt_z : √(1 + ‖eopStencil 1 (1 / 2) p₀ z‖ ^ 2) = 9 / 7 := by
    rw [norm_sq_fin2_eq, hst_z0, hst_z1,
      show (1 : ℝ) + ((4 / 7) ^ 2 + (4 / 7) ^ 2) = (9 / 7) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hinner_grad : ⟪eopSmoothGrad 1 (1 / 2) z - eopSmoothGrad 1 (1 / 2) 0, e₀⟫_ℝ = 16 / 9 := by
    rw [eopSmoothGrad_zero, sub_zero, eopSmoothGrad_apply, huniv, Finset.sum_singleton,
      ContinuousLinearMap.adjoint_inner_left, inner_fin2_eq, eopAreaGrad_apply, eopAreaGrad_apply,
      hsqrt_z, hst_z0, hst_z1, hst_e0, hst_e1]; norm_num
  have hnorm_ge : (16 / 9 : ℝ) ≤ ‖eopSmoothGrad 1 (1 / 2) z - eopSmoothGrad 1 (1 / 2) 0‖ := by
    simpa only [hinner_grad, he₀_norm, mul_one] using
      real_inner_le_norm (eopSmoothGrad 1 (1 / 2) z - eopSmoothGrad 1 (1 / 2) 0) e₀
  have hbound := hnorm_ge.trans (hLip.lipschitz z 0); rw [hz_norm] at hbound
  have hsqrt3_lt : √3 < 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  linarith

/-- Strong convexity of `eopSmoothObj` on every bounded convex set `S` when `0 < h`. -/
theorem strongConvexOn_eopSmoothObj_of_isBounded {N : ℕ} {h : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N × Fin N))} (hh : 0 < h)
    (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S) :
    ∃ μ > 0, StrongConvexOn S μ (eopSmoothObj N h) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hS_bdd
  let R_st : ℝ := √3 / h * max R₀ 0
  let μ_st : ℝ := 1 / ((1 + R_st ^ 2) * √(1 + R_st ^ 2))
  have hμ_st_pos : 0 < μ_st :=
    div_pos zero_lt_one (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity)))
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_norm_sq_le_sum_norm_eopStencil_sq (N := N) hh
  refine ⟨μ_st * c, mul_pos hμ_st_pos hc_pos, hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem_st : ∀ {u}, u ∈ S → ∀ p, eopStencil N h p u ∈ closedBall 0 R_st := fun hu p ↦ by
    rw [mem_closedBall_zero_iff]
    exact ((eopStencil N h p).le_opNorm _).trans (mul_le_mul (norm_eopStencil_le hh p)
      ((mem_closedBall_zero_iff.1 (hR₀ hu)).trans (le_max_left R₀ 0)) (norm_nonneg _)
      (by positivity))
  have hsc_st := strongConvexOn_closedBall_eopAreaDensity R_st
  simp only [eopSmoothObj_apply, smul_eq_mul]
  calc
    ∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p (a • x + b • y))
        ≤ ∑ p : Fin N × Fin N,
            (a * eopAreaDensity (eopStencil N h p x) + b * eopAreaDensity (eopStencil N h p y) -
              a * b * (μ_st / 2 * ‖eopStencil N h p (x - y)‖ ^ 2)) :=
      Finset.sum_le_sum fun p _ ↦ by
        simpa only [map_add, map_smul, smul_eq_mul, ← map_sub] using
          hsc_st.2 (hmem_st hx p) (hmem_st hy p) ha hb hab
    _ = a * (∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p x)) +
          b * (∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p y)) -
          a * b * (μ_st / 2) * ∑ p : Fin N × Fin N, ‖eopStencil N h p (x - y)‖ ^ 2 := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    _ ≤ a * (∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p x)) +
          b * (∑ p : Fin N × Fin N, eopAreaDensity (eopStencil N h p y)) -
          a * b * (μ_st * c / 2 * ‖x - y‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hc_bound (x - y)) (by positivity : 0 ≤ a * b * (μ_st / 2))
      linarith

/-- Failure of global strong convexity of `eopSmoothObj` on `Set.univ` for `1 ≤ N` and
`0 < h`. -/
theorem not_exists_strongConvexOn_univ_eopSmoothObj {N : ℕ} {h : ℝ} (hN : 1 ≤ N) (hh : 0 < h) :
    ¬ ∃ μ > 0, StrongConvexOn univ μ (eopSmoothObj N h) := by
  rintro ⟨μ, hμ, hsc⟩
  let C : ℝ := (N : ℝ) ^ 2 * (√3 / h)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let t : ℝ := 2 * (C + 1) / μ
  have ht_pos : 0 < t := by positivity
  let z : EuclideanSpace ℝ (Fin N × Fin N) := t • EuclideanSpace.single (⟨0, hN⟩, ⟨0, hN⟩) 1
  have hz_norm : ‖z‖ = t := by simp [z, norm_smul, abs_of_pos ht_pos]
  have hlow := hsc.add_inner_add_half_le_of_hasFDerivAt (hasFDerivAt_eopSmoothObj N h 0) z
  simp only [eopSmoothObj_zero, eopSmoothGrad_zero, inner_zero_left, add_zero, sub_zero] at hlow
  have hupp : eopSmoothObj N h z ≤ (N : ℝ) ^ 2 + C * ‖z‖ := by
    refine ((Finset.sum_le_sum fun p _ ↦ (eopAreaDensity_le_one_add_norm _).trans
      (add_le_add_right (((eopStencil N h p).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (norm_eopStencil_le hh p) (norm_nonneg z))) 1))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]; dsimp only [C]; ring
  rw [hz_norm] at hlow hupp
  have hmul : μ / 2 * t = C + 1 := by dsimp only [t]; have : μ ≠ 0 := hμ.ne'; field_simp
  nlinarith

private lemma exists_pos_mul_norm_le_eopSmoothObj {N : ℕ} {h : ℝ} (hh : 0 < h) :
    ∃ α > 0, ∀ z : EuclideanSpace ℝ (Fin N × Fin N), α * ‖z‖ ≤ eopSmoothObj N h z := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_norm_sq_le_sum_norm_eopStencil_sq (N := N) hh
  refine ⟨√c, Real.sqrt_pos.2 hc_pos, fun z ↦ ?_⟩
  have hsq : (√c * ‖z‖) ^ 2 ≤ (eopSmoothObj N h z) ^ 2 :=
    ((by rw [mul_pow, Real.sq_sqrt hc_pos.le] : (√c * ‖z‖) ^ 2 = c * ‖z‖ ^ 2).trans_le
      ((hc_bound z).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _))).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_le_sum fun p _ ↦ norm_le_eopAreaDensity (eopStencil N h p z)) 2)
  have hpos : 0 ≤ eopSmoothObj N h z := (sq_nonneg (N : ℝ)).trans (card_sq_le_eopSmoothObj N h z)
  exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hpos))

end SmoothObjective

/-! ### 4. Max-penalty subdifferential, proximal operator, and global minimizer uniqueness -/

section MaxPenalty

/-- 1D coordinate obstacle penalty `lam * max (φ_i - u_i) 0`. -/
def eopMaxPenaltyCoord (lam φ_i u_i : ℝ) : ℝ := lam * max (φ_i - u_i) 0

/-- Defining formula for `eopMaxPenaltyCoord`. -/
theorem eopMaxPenaltyCoord_def (lam φ_i : ℝ) :
    eopMaxPenaltyCoord lam φ_i = fun u_i ↦ lam * max (φ_i - u_i) 0 := rfl

@[simp, grind =]
theorem eopMaxPenaltyCoord_apply (lam φ_i u_i : ℝ) :
    eopMaxPenaltyCoord lam φ_i u_i = lam * max (φ_i - u_i) 0 := rfl

/-- Separable grid obstacle penalty `g(u) = ∑ p, lam * max (φ p - u p) 0`. -/
def eopMaxPenaltyObj {N : ℕ} (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N × Fin N)) :
    EuclideanSpace ℝ (Fin N × Fin N) → ℝ :=
  separableObj (fun p s ↦ eopMaxPenaltyCoord lam (φ p) s)

/-- Defining formula for `eopMaxPenaltyObj` via `separableObj`. -/
theorem eopMaxPenaltyObj_def {N : ℕ} (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopMaxPenaltyObj lam φ = separableObj (fun p s ↦ eopMaxPenaltyCoord lam (φ p) s) := rfl

@[simp, grind =]
theorem eopMaxPenaltyObj_apply {N : ℕ} (lam : ℝ) (φ u : EuclideanSpace ℝ (Fin N × Fin N)) :
    eopMaxPenaltyObj lam φ u = ∑ p : Fin N × Fin N, eopMaxPenaltyCoord lam (φ p) (u p) := by
  rw [eopMaxPenaltyObj_def, separableObj_apply]

private lemma eopMaxPenaltyObj_nonneg {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (φ u : EuclideanSpace ℝ (Fin N × Fin N)) : 0 ≤ eopMaxPenaltyObj lam φ u := by
  rw [eopMaxPenaltyObj_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hlam (le_max_right _ 0)

/-- Global convexity of `eopMaxPenaltyCoord lam φ_i` on `ℝ` for `0 ≤ lam`. -/
theorem convexOn_eopMaxPenaltyCoord {lam : ℝ} (hlam : 0 ≤ lam) (φ_i : ℝ) :
    ConvexOn ℝ univ (eopMaxPenaltyCoord lam φ_i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [eopMaxPenaltyCoord_apply, smul_eq_mul]
  rw [show a * (lam * max (φ_i - x) 0) + b * (lam * max (φ_i - y) 0) =
    lam * (a * max (φ_i - x) 0 + b * max (φ_i - y) 0) by ring]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hlam
  · rw [show φ_i - (a * x + b * y) = a * (φ_i - x) + b * (φ_i - y) by
      linear_combination φ_i * hab.symm]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ 0)) (mul_nonneg hb (le_max_right _ 0))

/-- Global convexity of `eopMaxPenaltyObj lam φ` for `0 ≤ lam`. -/
theorem convexOn_eopMaxPenaltyObj {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (φ : EuclideanSpace ℝ (Fin N × Fin N)) : ConvexOn ℝ univ (eopMaxPenaltyObj lam φ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [eopMaxPenaltyObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (convexOn_eopMaxPenaltyCoord hlam (φ p)).2 (mem_univ (x p)) (mem_univ (y p)) ha hb hab

private lemma continuous_eopMaxPenaltyObj {N : ℕ} (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N × Fin N)) :
    Continuous (eopMaxPenaltyObj lam φ) := by
  rw [show eopMaxPenaltyObj lam φ = fun u ↦ ∑ p : Fin N × Fin N, lam * max (φ p - u p) 0 by
    ext u; rw [eopMaxPenaltyObj_apply]; rfl]
  fun_prop

private lemma eopMaxPenaltyEReal_eq {N : ℕ} (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N × Fin N)) :
    separableERealObj (fun p s ↦ (eopMaxPenaltyCoord lam (φ p) s : EReal)) =
      fun u ↦ (eopMaxPenaltyObj lam φ u : EReal) := by
  ext u; rw [eopMaxPenaltyObj_def]
  exact separableERealObj_coe (fun p s ↦ eopMaxPenaltyCoord lam (φ p) s) u

/-- Global existence and uniqueness of the minimizer of (`EOP-1`) for `0 < h` and `0 ≤ lam`. -/
theorem existsUnique_isMinOn_eopComposite {N : ℕ} {h lam : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam)
    (φ : EuclideanSpace ℝ (Fin N × Fin N)) :
    ∃! uStar : EuclideanSpace ℝ (Fin N × Fin N),
      IsMinOn (fun u ↦ eopSmoothObj N h u + eopMaxPenaltyObj lam φ u) univ uStar := by
  let F : EuclideanSpace ℝ (Fin N × Fin N) → ℝ :=
    fun u ↦ eopSmoothObj N h u + eopMaxPenaltyObj lam φ u
  obtain ⟨α, hα_pos, hcoerc⟩ := exists_pos_mul_norm_le_eopSmoothObj (N := N) hh
  have hF_coerc : ∀ u, α * ‖u‖ ≤ F u := fun u ↦
    (hcoerc u).trans (le_add_of_nonneg_right (eopMaxPenaltyObj_nonneg hlam φ u))
  let R : ℝ := F 0 / α
  have h0_mem : (0 : EuclideanSpace ℝ (Fin N × Fin N)) ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff, norm_zero]
    exact div_nonneg ((by simp : (0 : ℝ) = α * ‖(0 : EuclideanSpace ℝ _)‖).trans_le (hF_coerc 0))
      hα_pos.le
  obtain ⟨uStar, _, huStar_minK⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N × Fin N)) R).exists_isMinOn ⟨0, h0_mem⟩
      ((hasLipschitzGrad_eopSmoothObj_eight hh).continuous.add
        (continuous_eopMaxPenaltyObj lam φ)).continuousOn
  have huStar_min : IsMinOn F univ uStar := isMinOn_univ_iff.2 fun u ↦ by
    by_cases hu : u ∈ closedBall 0 R
    · exact huStar_minK hu
    · have hgt : R < ‖u‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hu)
      exact (huStar_minK h0_mem).trans (((by dsimp [R]; field_simp : F 0 = α * R).trans_lt
        (mul_lt_mul_of_pos_left hgt hα_pos)).trans_le (hF_coerc u)).le
  have hF_strict := (strictConvexOn_eopSmoothObj hh.ne').add_convexOn
    (convexOn_eopMaxPenaltyObj hlam φ)
  refine ⟨uStar, huStar_min, fun v hv ↦ ?_⟩
  by_contra hne
  have hmid := hF_strict.2 (mem_univ v) (mem_univ uStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  change F ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • uStar) < 1 / 2 * F v + 1 / 2 * F uStar at hmid
  linarith [isMinOn_univ_iff.1 huStar_min ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • uStar),
    isMinOn_univ_iff.1 hv uStar]

/-- Exact piecewise 1D subdifferential of `eopMaxPenaltyCoord lam φ_i` (`0 ≤ lam`). -/
theorem subdifferential_eopMaxPenaltyCoord {lam : ℝ} (hlam : 0 ≤ lam) (φ_i u_i : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun s : ℝ ↦ (eopMaxPenaltyCoord lam φ_i s : EReal)) u_i =
      if u_i < φ_i then {-lam} else if u_i = φ_i then Set.Icc (-lam) 0 else {0} := by
  ext q
  have hrefl : q ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun s : ℝ ↦ (eopMaxPenaltyCoord lam φ_i s : EReal)) u_i ↔
      -q ∈ TauCeti.subdifferential (innerₗ ℝ) (fun t : ℝ ↦ ((lam * max t 0 : ℝ) : EReal))
        (φ_i - u_i) := by
    rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
    simp only [eopMaxPenaltyCoord_apply, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    refine ⟨fun h t ↦ ?_, fun h s ↦ ?_⟩
    · have ht := h (φ_i - t); rw [sub_sub_cancel] at ht; linarith
    · linarith [h (φ_i - s)]
  rw [hrefl, subdifferential_scaled_relu_eq hlam (φ_i - u_i)]
  rcases lt_trichotomy u_i φ_i with hlt | rfl | hgt
  · simp [hlt, show φ_i - u_i ≠ 0 by linarith, show 0 < φ_i - u_i by linarith, neg_eq_iff_eq_neg]
  · simp only [lt_irrefl, sub_self, ↓reduceIte, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;>
      exact ⟨by linarith, by linarith⟩
  · simp [not_lt.2 hgt.le, hgt.ne', show φ_i - u_i ≠ 0 by linarith,
      not_lt.2 (by linarith : φ_i - u_i ≤ 0)]

/-- Exact grid subdifferential characterization of `eopMaxPenaltyObj lam φ` (`0 ≤ lam`). -/
theorem mem_subdifferential_eopMaxPenaltyObj_iff {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (φ u q : EuclideanSpace ℝ (Fin N × Fin N)) :
    q ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin N × Fin N)))
        (fun z ↦ (eopMaxPenaltyObj lam φ z : EReal)) u ↔
      ∀ p : Fin N × Fin N,
        q p ∈ (if u p < φ p then {-lam} else if u p = φ p then Set.Icc (-lam) 0 else {0}) := by
  rw [← eopMaxPenaltyEReal_eq lam φ, mem_subdifferential_separableERealObj_iff
    (g := fun p s ↦ (eopMaxPenaltyCoord lam (φ p) s : EReal))
    (fun _ ↦ EReal.coe_ne_top _) (fun _ _ ↦ EReal.coe_ne_bot _)]
  exact forall_congr' fun p ↦ by rw [subdifferential_eopMaxPenaltyCoord hlam (φ p) (u p)]

/-- Exact piecewise 1D Moreau–Yosida resolvent (`prox`) of `eopMaxPenaltyCoord lam φ_i` for
stepsize `0 < γ` and penalty `0 ≤ lam`. -/
theorem moreauYosidaResolvent_eopMaxPenaltyCoord {lam : ℝ} {γ : ℝ≥0} (hlam : 0 ≤ lam)
    (hγ : 0 < γ) (φ_i v_i : ℝ) :
    TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (eopMaxPenaltyCoord lam φ_i s : EReal)) γ v_i =
      {if v_i < φ_i - (γ : ℝ) * lam then v_i + (γ : ℝ) * lam
        else if v_i ≤ φ_i then φ_i else v_i} := by
  let ψ₁ : ℝ → EReal := fun s ↦ (eopMaxPenaltyCoord lam φ_i s : EReal)
  have hprop : TauCeti.IsProper ψ₁ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : ℝ × ℝ | ψ₁ p.1 ≤ p.2} := by
    simpa only [ψ₁, mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_eopMaxPenaltyCoord hlam φ_i)
  set pStar : ℝ :=
    if v_i < φ_i - (γ : ℝ) * lam then v_i + (γ : ℝ) * lam else if v_i ≤ φ_i then φ_i else v_i
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hpStar : pStar ∈ TauCeti.moreauYosidaResolvent ψ₁ γ v_i := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hγ,
      subdifferential_eopMaxPenaltyCoord hlam φ_i pStar, smul_eq_mul]
    by_cases h1 : v_i < φ_i - (γ : ℝ) * lam
    · have hp_eq : pStar = v_i + (γ : ℝ) * lam := by simp [pStar, h1]
      have hlt : v_i + (γ : ℝ) * lam < φ_i := by linarith
      simp only [hp_eq, hlt, ↓reduceIte, Set.mem_singleton_iff]
      have : (γ : ℝ) ≠ 0 := hγ_pos.ne'; field_simp; ring
    · by_cases h2 : v_i ≤ φ_i
      · have hp_eq : pStar = φ_i := by simp [pStar, h1, h2]
        simp only [hp_eq, lt_irrefl, ↓reduceIte, Set.mem_Icc, inv_mul_eq_div]
        exact ⟨(le_div_iff₀ hγ_pos).2 (by linarith),
          div_nonpos_of_nonpos_of_nonneg (by linarith) hγ_pos.le⟩
      · have hp_eq : pStar = v_i := by simp [pStar, h1, h2]
        have hgt : φ_i < v_i := not_le.1 h2
        simp [hp_eq, not_lt.2 hgt.le, hgt.ne']
  exact (TauCeti.subsingleton_moreauYosidaResolvent hprop hconv hγ v_i).eq_singleton_of_mem hpStar

/-- Exact piecewise 1D `TauCeti.proximalMap` formula for `eopMaxPenaltyCoord lam φ_i` (`0 < γ`,
`0 ≤ lam`). -/
theorem proximalMap_eopMaxPenaltyCoord {lam : ℝ} {γ : ℝ≥0} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (φ_i v_i : ℝ) :
    TauCeti.proximalMap (fun s : ℝ ↦ (eopMaxPenaltyCoord lam φ_i s : EReal)) γ v_i =
      if v_i < φ_i - (γ : ℝ) * lam then v_i + (γ : ℝ) * lam
        else if v_i ≤ φ_i then φ_i else v_i := by
  have hres := moreauYosidaResolvent_eopMaxPenaltyCoord hlam hγ φ_i v_i
  have hmem := TauCeti.proximalMap_mem_of_nonempty (hres ▸ singleton_nonempty _)
  rwa [hres, Set.mem_singleton_iff] at hmem

/-- Unit-stepsize (`γ = 1`) Moreau–Yosida resolvent of `eopMaxPenaltyCoord lam φ_i` (`0 ≤ lam`). -/
theorem moreauYosidaResolvent_eopMaxPenaltyCoord_one {lam : ℝ} (hlam : 0 ≤ lam) (φ_i v_i : ℝ) :
    TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (eopMaxPenaltyCoord lam φ_i s : EReal)) 1 v_i =
      {if v_i + lam < φ_i then v_i + lam else if v_i ≤ φ_i then φ_i else v_i} := by
  rw [moreauYosidaResolvent_eopMaxPenaltyCoord hlam one_pos φ_i v_i]
  congr 1; simp only [NNReal.coe_one, one_mul]
  by_cases h : v_i + lam < φ_i
  · have h' : v_i < φ_i - lam := by linarith
    simp [h, h']
  · have h' : ¬ v_i < φ_i - lam := by linarith
    simp [h, h']

end MaxPenalty

/-! ### 5. 2D full-weighting restriction and end-to-end `MGProx` convergence on (`EOP-1`) -/

section FullWeightingAndMGProx

/-- Interior 2D full-weighting restriction operator with stencil `(1 / 8) [1, 2, 1]^⊤ ⊗ [1, 2, 1]`
mapping fine grid `Fin (2 * M + 1) × Fin (2 * M + 1)` to coarse grid `Fin M × Fin M`. -/
def eopFullWeighting2D (M : ℕ) :
    EuclideanSpace ℝ (Fin (2 * M + 1) × Fin (2 * M + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin M × Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun P ↦
        (1 / 8 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          (![(1 : ℝ), 2, 1] a * ![(1 : ℝ), 2, 1] b) *
            u (⟨2 * P.1.1 + a.1, by omega⟩, ⟨2 * P.2.1 + b.1, by omega⟩)
      map_add' := fun x y ↦ by ext P; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext P; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm r (1 / 8 : ℝ), mul_assoc]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring }

/-- Defining formula for `eopFullWeighting2D`. -/
theorem eopFullWeighting2D_def (M : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 * M + 1) × Fin (2 * M + 1))) :
    eopFullWeighting2D M u = WithLp.toLp 2 fun P ↦
      (1 / 8 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        (![(1 : ℝ), 2, 1] a * ![(1 : ℝ), 2, 1] b) *
          u (⟨2 * P.1.1 + a.1, by omega⟩, ⟨2 * P.2.1 + b.1, by omega⟩) := rfl

@[simp, grind =]
theorem eopFullWeighting2D_apply (M : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 * M + 1) × Fin (2 * M + 1))) (P : Fin M × Fin M) :
    eopFullWeighting2D M u P =
      (1 / 8 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        (![(1 : ℝ), 2, 1] a * ![(1 : ℝ), 2, 1] b) *
          u (⟨2 * P.1.1 + a.1, by omega⟩, ⟨2 * P.2.1 + b.1, by omega⟩) := rfl

/-- Constant-vector weight-sum identity `(eopFullWeighting2D M (fun _ ↦ α)) P = 2 * α` verifying
that the `(1 / 8) [1, 2, 1]^⊤ ⊗ [1, 2, 1]` stencil weights sum to `(1 / 8) * 16 = 2`. -/
theorem eopFullWeighting2D_const (M : ℕ) (α : ℝ) (P : Fin M × Fin M) :
    eopFullWeighting2D M (WithLp.toLp 2 fun _ ↦ α) P = 2 * α := by
  rw [eopFullWeighting2D_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (1 / 8 : ℝ) * (((1 * 1 * α + 1 * 2 * α + 1 * 1 * α) +
    (2 * 1 * α + 2 * 2 * α + 2 * 1 * α)) + (1 * 1 * α + 1 * 2 * α + 1 * 1 * α)) = 2 * α
  ring

private lemma isBounded_mgproxSublevelSet_eop {N : ℕ} {h lam : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam)
    (φ x_init : EuclideanSpace ℝ (Fin N × Fin N)) :
    Bornology.IsBounded
      (mgproxSublevelSet (eopSmoothObj N h)
        (separableERealObj fun p s ↦ (eopMaxPenaltyCoord lam (φ p) s : EReal)) x_init) := by
  obtain ⟨α, hα_pos, hcoerc⟩ := exists_pos_mul_norm_le_eopSmoothObj (N := N) hh
  let ψ₀ := separableERealObj fun p s ↦ (eopMaxPenaltyCoord lam (φ p) s : EReal)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨TauCeti.compositeObj (eopSmoothObj N h) ψ₀ x_init / α, fun u hu ↦ ?_⟩
  rw [mem_mgproxSublevelSet_iff] at hu
  rw [mem_closedBall_zero_iff, le_div_iff₀ hα_pos, mul_comm]
  have hcomp_u : TauCeti.compositeObj (eopSmoothObj N h) ψ₀ u =
      eopSmoothObj N h u + eopMaxPenaltyObj lam φ u := by
    dsimp only [ψ₀]; rw [eopMaxPenaltyEReal_eq, TauCeti.compositeObj_coe]
  exact (hcoerc u).trans
    ((le_add_of_nonneg_right (eopMaxPenaltyObj_nonneg hlam φ u)).trans (hcomp_u ▸ hu.2))

/-- End-to-end global $\mathcal{O}(1 / (k + 1))$ functional suboptimality convergence of
`mgproxTwoLevelIter` applied directly to (`EOP-1`). -/
theorem compositeObj_mgproxTwoLevelIter_eop_sub_le {N : ℕ} {h lam L₀ : ℝ} {γ₀ : ℝ≥0}
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    (hh : 0 < h) (hlam : 0 ≤ lam) (hL₀ : 0 < L₀)
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ (eopSmoothObj N h) (eopSmoothGrad N h))
    (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (c : ℝ)
    (Rbar : EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] H₁) (F₁ : H₁ → ℝ) (nSteps : ℕ)
    {φ uStar : EuclideanSpace ℝ (Fin N × Fin N)}
    (huStar : IsMinOn (fun u ↦ eopSmoothObj N h u + eopMaxPenaltyObj lam φ u) univ uStar)
    (x_init : EuclideanSpace ℝ (Fin N × Fin N)) (k : ℕ) :
    let g_coord : Fin N × Fin N → ℝ → ℝ := fun p s ↦ eopMaxPenaltyCoord lam (φ p) s
    let ψ₀ : EuclideanSpace ℝ (Fin N × Fin N) → EReal :=
      separableERealObj (fun p s ↦ (g_coord p s : EReal))
    let xSeq := mgproxTwoLevelIter (eopSmoothObj N h) (eopSmoothGrad N h) g_coord γ₀ c Rbar F₁
      nSteps x_init
    TauCeti.compositeObj (eopSmoothObj N h) ψ₀ (xSeq k) -
        TauCeti.compositeObj (eopSmoothObj N h) ψ₀ uStar ≤
      max (8 * mgproxSublevelDiam (eopSmoothObj N h) ψ₀ x_init ^ 2 * L₀)
        (TauCeti.compositeObj (eopSmoothObj N h) ψ₀ x_init -
          TauCeti.compositeObj (eopSmoothObj N h) ψ₀ uStar) / (k + 1 : ℝ) := by
  dsimp only
  set g_coord : Fin N × Fin N → ℝ → ℝ := fun p s ↦ eopMaxPenaltyCoord lam (φ p) s
  set ψ₀ := separableERealObj (fun p s ↦ (g_coord p s : EReal))
  set xSeq := mgproxTwoLevelIter (eopSmoothObj N h) (eopSmoothGrad N h) g_coord γ₀ c Rbar F₁
    nSteps x_init
  obtain ⟨y₀, z₀, hseq⟩ := isMGProxIterSeq_mgproxTwoLevelIter (eopSmoothObj N h)
    (eopSmoothGrad N h) g_coord γ₀ c Rbar F₁ nSteps x_init
  have hψ₀_eq : ψ₀ = fun u ↦ (eopMaxPenaltyObj lam φ u : EReal) := eopMaxPenaltyEReal_eq lam φ
  have hψ₀_prop : TauCeti.IsProper ψ₀ := hψ₀_eq ▸ TauCeti.isProper_coe _
  have hψ₀_lsc : LowerSemicontinuous ψ₀ := hψ₀_eq ▸
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      (continuous_eopMaxPenaltyObj lam φ).lowerSemicontinuous EReal.coe_strictMono.monotone
  have hψ₀_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin N × Fin N) × ℝ | ψ₀ p.1 ≤ p.2} := by
    rw [hψ₀_eq]; simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_eopMaxPenaltyObj hlam φ)
  have hx0_top : ψ₀ (xSeq 0) ≠ ⊤ := by rw [hψ₀_eq]; exact EReal.coe_ne_top _
  have huStar_top : ψ₀ uStar ≠ ⊤ := by rw [hψ₀_eq]; exact EReal.coe_ne_top _
  have hmin_dom : ∀ z, ψ₀ z ≠ ⊤ →
      TauCeti.compositeObj (eopSmoothObj N h) ψ₀ uStar ≤
        TauCeti.compositeObj (eopSmoothObj N h) ψ₀ z := fun z _ ↦ by
    simpa only [hψ₀_eq, TauCeti.compositeObj_coe] using isMinOn_univ_iff.1 huStar z
  have hbdd : Bornology.IsBounded (mgproxSublevelSet (eopSmoothObj N h) ψ₀ (xSeq 0)) := by
    simpa only [xSeq, mgproxTwoLevelIter_zero] using
      isBounded_mgproxSublevelSet_eop hh hlam φ x_init
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  set δ : ℝ := mgproxSublevelDiam (eopSmoothObj N h) ψ₀ (xSeq 0)
  set F₀ : EuclideanSpace ℝ (Fin N × Fin N) → ℝ := TauCeti.compositeObj (eopSmoothObj N h) ψ₀
  have hnorm_le_δ : ∀ n : ℕ, ‖xSeq n - uStar‖ ≤ δ := fun n ↦ by
    rw [← dist_eq_norm, show δ = Metric.diam (mgproxSublevelSet (eopSmoothObj N h) ψ₀ (xSeq 0)) from
      mgproxSublevelDiam_def _ _ _]
    exact Metric.dist_le_diam_of_mem hbdd
      ⟨hseq.psi_x_ne_top hψ₀_prop hψ₀_lsc hψ₀_conv hγ₀_pos hx0_top n,
        hseq.compositeObj_x_le_init hψ₀_prop hψ₀_lsc hψ₀_conv hf₀_lip hL₀ hγ₀ hx0_top n⟩
      ⟨huStar_top, hmin_dom (xSeq 0) hx0_top⟩
  have herr : ∀ n : ℕ, F₀ (xSeq (n + 1)) - F₀ uStar ≤ δ * L₀ * ‖xSeq n - y₀ n‖ := fun n ↦ by
    have hqi := hseq.quadOverestimator_le_compositeObj_sub_succ hψ₀_prop hψ₀_lsc hψ₀_conv
      (convexOn_eopSmoothObj N h) hf₀_lip hL₀ hγ₀ huStar_top n
    change L₀ * ⟪xSeq n - y₀ n, uStar - xSeq n⟫_ℝ + L₀ / 2 * ‖y₀ n - xSeq n‖ ^ 2 ≤
      F₀ uStar - F₀ (xSeq (n + 1)) at hqi
    have hneg : L₀ * (-⟪xSeq n - y₀ n, uStar - xSeq n⟫_ℝ) =
        L₀ * ⟪xSeq n - y₀ n, xSeq n - uStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hsq_nonneg : 0 ≤ L₀ / 2 * ‖y₀ n - xSeq n‖ ^ 2 := by positivity
    exact ((by linarith : F₀ (xSeq (n + 1)) - F₀ uStar ≤
      L₀ * ⟪xSeq n - y₀ n, xSeq n - uStar⟫_ℝ).trans (mul_le_mul_of_nonneg_left
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hnorm_le_δ n) (norm_nonneg _)))
        hL₀.le)).trans_eq (by ring)
  set C : ℝ := max (8 * δ ^ 2 * L₀) (F₀ (xSeq 0) - F₀ uStar)
  have hδ_nonneg : 0 ≤ δ := mgproxSublevelDiam_nonneg (eopSmoothObj N h) ψ₀ (xSeq 0)
  change F₀ (xSeq k) - F₀ uStar ≤ C / (k + 1 : ℝ)
  by_cases hδ0 : δ = 0
  · have hnorm0 := hδ0 ▸ hnorm_le_δ k
    rw [sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _))), sub_self]
    exact div_nonneg ((by positivity : 0 ≤ 8 * δ ^ 2 * L₀).trans (le_max_left _ _)) (by positivity)
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
    let μ : ℝ := C / 4
    have hμ_pos : 0 < μ :=
      div_pos ((by positivity : 0 < 8 * δ ^ 2 * L₀).trans_le (le_max_left _ _)) (by norm_num)
    have hμ_ge : 2 * δ ^ 2 * L₀ ≤ μ := by
      have : 8 * δ ^ 2 * L₀ ≤ C := le_max_left _ _; dsimp only [μ]; linarith
    have hinit : F₀ (xSeq 0) - F₀ uStar ≤ 4 * μ := by
      have : F₀ (xSeq 0) - F₀ uStar ≤ C := le_max_right _ _; dsimp only [μ]; linarith
    have hrec : ∀ n : ℕ, (F₀ (xSeq (n + 1)) - F₀ uStar) ^ 2 / μ ≤
        F₀ (xSeq n) - F₀ (xSeq (n + 1)) := fun n ↦ by
      have hgap : 0 ≤ F₀ (xSeq (n + 1)) - F₀ uStar :=
        sub_nonneg.2 (hmin_dom (xSeq (n + 1))
          (hseq.psi_x_ne_top hψ₀_prop hψ₀_lsc hψ₀_conv hγ₀_pos hx0_top (n + 1)))
      have herr_n := norm_sub_rev (xSeq n) (y₀ n) ▸ herr n
      have hdiv1 := div_le_div_of_nonneg_left (sq_nonneg (F₀ (xSeq (n + 1)) - F₀ uStar))
        (by positivity) hμ_ge
      have hstep := div_le_div_of_nonneg_right (pow_le_pow_left₀ hgap herr_n 2)
        (by positivity : 0 ≤ 2 * δ ^ 2 * L₀)
      have hsimp : (δ * L₀ * ‖y₀ n - xSeq n‖) ^ 2 / (2 * δ ^ 2 * L₀) =
          L₀ / 2 * ‖y₀ n - xSeq n‖ ^ 2 := by
        have : δ ≠ 0 := hδ_pos.ne'; have : L₀ ≠ 0 := hL₀.ne'; field_simp
      rw [hsimp] at hstep
      exact hdiv1.trans (hstep.trans (hseq.half_mul_norm_sub_sq_le_compositeObj_sub_succ
        hψ₀_prop hψ₀_lsc hψ₀_conv hf₀_lip hL₀ hγ₀ hx0_top n))
    simpa only [show 4 * μ = C by dsimp [μ]; ring] using
      mgproxSeq_sub_le_four_mul_div_succ (ω := fun n ↦ F₀ (xSeq n)) hμ_pos hinit hrec k

/-- Concrete nontrivial `M = 1` (`Fin 3 × Fin 3 → Fin 1 × Fin 1`) two-level `MGProx` witness on
(`EOP-1`) with `eopFullWeighting2D 1`, prolongation factor `c = 2`, active obstacle violation at
`x_init`, moving trajectory `xSeq 0 ≠ xSeq 1`, fixed-point preservation at `uStar`, and global
$\mathcal{O}(1 / (k + 1))$ convergence. -/
theorem eop_mgprox_witness :
    ∃ (γ₀ : ℝ≥0) (φ x_init uStar : EuclideanSpace ℝ (Fin 3 × Fin 3))
      (F₁ : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ),
      let g_coord : Fin 3 × Fin 3 → ℝ → ℝ := fun p s ↦ eopMaxPenaltyCoord 1 (φ p) s
      let ψ₀ : EuclideanSpace ℝ (Fin 3 × Fin 3) → EReal :=
        separableERealObj (fun p s ↦ (g_coord p s : EReal))
      let xSeq := mgproxTwoLevelIter (eopSmoothObj 3 (1 / 4)) (eopSmoothGrad 3 (1 / 4)) g_coord γ₀
        2 (eopFullWeighting2D 1) F₁ 50 x_init
      0 < γ₀ ∧ xSeq 0 ≠ xSeq 1 ∧
        IsMinOn (fun u ↦ eopSmoothObj 3 (1 / 4) u + eopMaxPenaltyObj 1 φ u) univ uStar ∧
        mgproxTwoLevelStepExec (eopSmoothObj 3 (1 / 4)) (eopSmoothGrad 3 (1 / 4)) g_coord γ₀
          2 (eopFullWeighting2D 1) F₁ 50 uStar = uStar ∧
        ∀ k : ℕ,
          TauCeti.compositeObj (eopSmoothObj 3 (1 / 4)) ψ₀ (xSeq k) -
              TauCeti.compositeObj (eopSmoothObj 3 (1 / 4)) ψ₀ uStar ≤
            max (8 * mgproxSublevelDiam (eopSmoothObj 3 (1 / 4)) ψ₀ x_init ^ 2 * 128)
              (TauCeti.compositeObj (eopSmoothObj 3 (1 / 4)) ψ₀ x_init -
                TauCeti.compositeObj (eopSmoothObj 3 (1 / 4)) ψ₀ uStar) / (k + 1 : ℝ) := by
  let γ₀ : ℝ≥0 := ⟨1 / 128, by norm_num⟩
  let φ : EuclideanSpace ℝ (Fin 3 × Fin 3) := 0
  let x_init : EuclideanSpace ℝ (Fin 3 × Fin 3) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  let F₁ : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ :=
    fun u₁ ↦ (1 / 2 : ℝ) * ‖u₁‖ ^ 2 + eopMaxPenaltyObj 1 0 u₁
  let g_coord : Fin 3 × Fin 3 → ℝ → ℝ := fun p s ↦ eopMaxPenaltyCoord 1 (φ p) s
  let ψ₀ := separableERealObj (fun p s ↦ (g_coord p s : EReal))
  have hγ₀_coe : (γ₀ : ℝ) = 1 / 128 := rfl
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (by rw [hγ₀_coe]; norm_num)
  have hf₀_lip :
      TauCeti.HasLipschitzGrad 128 (eopSmoothObj 3 (1 / 4)) (eopSmoothGrad 3 (1 / 4)) := by
    simpa only [show (8 : ℝ) / (1 / 4 : ℝ) ^ 2 = 128 by norm_num] using
      hasLipschitzGrad_eopSmoothObj_eight (N := 3) (h := 1 / 4) (by norm_num)
  have huStar : IsMinOn (fun u ↦ eopSmoothObj 3 (1 / 4) u + eopMaxPenaltyObj 1 φ u) univ 0 := by
    rw [isMinOn_univ_iff]; intro u
    have hsm := (eopSmoothObj_zero 3 (1 / 4)).trans_le (card_sq_le_eopSmoothObj 3 (1 / 4) u)
    have hpen0 : eopMaxPenaltyObj 1 φ 0 = 0 := by
      simp [φ, eopMaxPenaltyObj_apply, eopMaxPenaltyCoord_apply]
    rw [hpen0, add_zero]
    exact hsm.trans (le_add_of_nonneg_right (eopMaxPenaltyObj_nonneg zero_le_one φ u))
  have hF₁_sc : StrongConvexOn univ 1 F₁ := by
    refine strongConvexOn_add_of_convexOn ?_ (convexOn_eopMaxPenaltyObj zero_le_one 0)
    rw [strongConvexOn_iff_convex]
    simpa only [one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
  have hF₁_cont : Continuous F₁ :=
    ((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).add (continuous_eopMaxPenaltyObj 1 0)
  have hψ₀_eq : ψ₀ = fun u ↦ (eopMaxPenaltyObj 1 φ u : EReal) := eopMaxPenaltyEReal_eq 1 φ
  have hψ₀_prop : TauCeti.IsProper ψ₀ := hψ₀_eq ▸ TauCeti.isProper_coe _
  have hψ₀_lsc : LowerSemicontinuous ψ₀ := hψ₀_eq ▸
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      (continuous_eopMaxPenaltyObj 1 φ).lowerSemicontinuous EReal.coe_strictMono.monotone
  have hψ₀_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 3 × Fin 3) × ℝ | ψ₀ p.1 ≤ p.2} := by
    rw [hψ₀_eq]; simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_eopMaxPenaltyObj zero_le_one φ)
  have hy_ne_init : TauCeti.proxGradStep (eopSmoothGrad 3 (1 / 4)) ψ₀ γ₀ x_init ≠ x_init := by
    intro hfp
    have hmin_init := (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hψ₀_prop
      hψ₀_lsc hψ₀_conv hγ₀_pos (convexOn_eopSmoothObj 3 (1 / 4)) hf₀_lip.hasFDerivAt x_init).1 hfp 0
    rw [hψ₀_eq, TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe,
      EReal.coe_le_coe_iff] at hmin_init
    have h0_val : eopSmoothObj 3 (1 / 4) 0 + eopMaxPenaltyObj 1 φ 0 = 9 := by
      simp [φ, eopMaxPenaltyObj_apply, eopMaxPenaltyCoord_apply]
    have hinit_sm : (9 : ℝ) ≤ eopSmoothObj 3 (1 / 4) x_init :=
      (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ 2).trans (card_sq_le_eopSmoothObj 3 (1 / 4) x_init)
    have hinit_pen : eopMaxPenaltyObj 1 φ x_init = 9 := by
      simp [φ, x_init, eopMaxPenaltyObj_apply, eopMaxPenaltyCoord_apply, Fintype.card_prod]
    linarith
  obtain ⟨ySeq, zSeq, hseq⟩ := isMGProxIterSeq_mgproxTwoLevelIter (eopSmoothObj 3 (1 / 4))
    (eopSmoothGrad 3 (1 / 4)) g_coord γ₀ 2 (eopFullWeighting2D 1) F₁ 50 x_init
  have hx0_ne_x1 :
      mgproxTwoLevelIter (eopSmoothObj 3 (1 / 4)) (eopSmoothGrad 3 (1 / 4)) g_coord γ₀ 2
        (eopFullWeighting2D 1) F₁ 50 x_init 0 ≠
      mgproxTwoLevelIter (eopSmoothObj 3 (1 / 4)) (eopSmoothGrad 3 (1 / 4)) g_coord γ₀ 2
        (eopFullWeighting2D 1) F₁ 50 x_init 1 := by
    intro heq
    have hx0_top : ψ₀ (mgproxTwoLevelIter (eopSmoothObj 3 (1 / 4)) (eopSmoothGrad 3 (1 / 4))
        g_coord γ₀ 2 (eopFullWeighting2D 1) F₁ 50 x_init 0) ≠ ⊤ := by
      rw [hψ₀_eq]; exact EReal.coe_ne_top _
    have hdesc := hseq.half_mul_norm_sub_sq_le_compositeObj_sub_succ hψ₀_prop hψ₀_lsc hψ₀_conv
      hf₀_lip (by norm_num : (0 : ℝ) < 128) hγ₀_coe hx0_top 0
    have hy0_ne : ySeq 0 - x_init ≠ 0 := sub_ne_zero.2 (by
      simpa only [hseq.y_eq_proxGradStep 0, mgproxTwoLevelIter_zero] using hy_ne_init)
    have hpos : 0 < (128 : ℝ) / 2 * ‖ySeq 0 - x_init‖ ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 hy0_ne))
    rw [← heq] at hdesc
    simp only [mgproxTwoLevelIter_zero, sub_self] at hdesc; linarith
  exact ⟨γ₀, φ, x_init, 0, F₁, hγ₀_pos, hx0_ne_x1, huStar,
    mgproxTwoLevelStepExec_eq_self_of_isMinOn 2 (eopFullWeighting2D 1) 50
      (convexOn_eopSmoothObj 3 (1 / 4)) (hasFDerivAt_eopSmoothObj 3 (1 / 4) 0)
      (fun p ↦ convexOn_eopMaxPenaltyCoord zero_le_one (φ p)) hγ₀_pos zero_lt_one hF₁_sc hF₁_cont
      huStar,
    fun k ↦ compositeObj_mgproxTwoLevelIter_eop_sub_le (by norm_num) zero_le_one (by norm_num)
      hf₀_lip hγ₀_coe 2 (eopFullWeighting2D 1) F₁ 50 huStar x_init k⟩

end FullWeightingAndMGProx

end Papers.arxiv_2302_04077
end
end
